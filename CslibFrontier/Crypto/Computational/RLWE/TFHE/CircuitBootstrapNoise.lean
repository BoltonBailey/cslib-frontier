/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrap
public import CslibFrontier.Probability.IID
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.RGSW.Concrete.Transfers
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circuit-Bootstrapping Key Laws, Error Games, and Sub-Gaussian Tails for TFHE

Probabilistic key-sampling laws, union bounds, independent sub-Gaussian tail bounds, and exact
`= 1` half-modulus sharpness theorems for TFHE private functional key switching (`PFKS`), circuit
bootstrapping (`LWE → RGSW`), and encrypted-selector CMux-tree selection on top of
`CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrap` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Key sampling laws and reusable tail bounds** (`pfksKeyLaw`, `circuitBootKeyLaw`,
   `pfksErrLawOfCoeff`, `toOuterMeasure_pfksKeyLaw_bind_le`,
   `toOuterMeasure_circuitBootKeyLaw_bind_le`, `pfksErrLaw_tail_subgaussian_le`): defines fresh
   uniform-mask sampling laws for `PrivFuncKSKey` (via `kskEncrypt`) and `CircuitBootKey` (composing
   `bkLaw` with two independent `pfksKeyLaw` draws for `-S` and `1`), together with composable
   outer-measure union bounds and independent sub-Gaussian `ℓ_∞` tails (background:
   [Hoeffding1963], [Vershynin2018]).
2. **Circuit-bootstrapping RGSW error game** (`circuitBootRGSWErrorGame`,
   `succProbability_circuitBootRGSWErrorGame_le`,
   `succProbability_circuitBootRGSWErrorGame_le_of_subgaussian`,
   `succProbability_circuitBootRGSWErrorGame_halfModulus_eq_one`): tests whether any row and
   coefficient of `circuitBootstrap` exceeds a target centered residual bound `B_out` under
   `castPoly S`; bounds the failure probability by the six-tail sum over the LWE secret Hamming
   weight, RLWE secret `ℓ_∞` norm, input error, and three key-error families; specializes to
   independent sub-Gaussian key errors; and proves exact `= 1` failure when the input error is
   shifted by `q / 2` and some gadget row satisfies `B_out + circuitBootNoiseBound ... <
   |(2 ^ (j₀ * b_out) : ZMod q).valMinAbs|`.
3. **Encrypted-selector CMux-tree decoding-error game** (`circuitBootCMuxTreeDecodeErrorGame`,
   `succProbability_circuitBootCMuxTreeDecodeErrorGame_le`,
   `succProbability_circuitBootCMuxTreeDecodeErrorGame_le_of_subgaussian`,
   `succProbability_circuitBootCMuxTreeDecodeErrorGame_halfModulus_eq_one`): samples `k`
   independent LWE selector ciphertexts, one shared `CircuitBootKey`, and `2 ^ k` noisy RLWE leaf
   ciphertexts, runs `cmuxTree` driven by `circuitBootstrap`, and checks `ZMod.modulusSwitch p`
   at target coefficient `idx`. Amortizes the shared secret and circuit-bootstrapping key tails
   once across all `k` selectors (`δ_sIn + δ_S + δ_bk + δ_pm + δ_pb + δ_leaf + ∑ lvl, δ_in lvl`),
   specializes to sub-Gaussian key errors, and proves exact `= 1` failure when any single selector
   coordinate receives a `q / 2` shift landing on a leaf with a distinct residue modulo `p`.

## Scope

* All upper bounds feed the deterministic worst-case budgets of `isRGSW_circuitBootstrap` and
  `rgswScaledDecryptCorrect_cmuxTree`: secrets and key-error families are controlled entrywise in
  `ℓ_∞` (and the binary LWE secret through `BitString.weight s_in ≤ W`), and the sampling
  randomness of inputs, keys, and leaves is independent conditional on `(s_in, S)`. No
  variance-based blind-rotation or PFKS noise bound is proved here.
* **Zero-proxy convention.** As in `CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian`, the
  sub-Gaussian tail theorems take no positivity hypothesis on the variance proxies `(σ_bk, σ_pm,
  σ_pb)`: at `σ = 0`, Lean's division gives `-t ^ 2 / 0 = 0`, yielding the trivial per-coordinate
  tail `2 * exp 0 = 2`.
* Because `ZMod.abs_valMinAbs_intCast_le` holds for every positive modulus `q`,
  `succProbability_circuitBootRGSWErrorGame_le` requires no `2 * B_out < q` side condition, and
  the CMux-tree theorems take no `[NeZero p]` or `[NeZero k]` premise (`p = 0` is handled directly
  by `rgswScaledDecryptCorrect_cmuxTree`, and `k = 0` makes the per-selector margin vacuous).
* Contrast with related library modules:
  - `CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrap` provides the deterministic
    algebraic `PFKS`, `circuitBootstrap`, and `circuitBootstrap_cmuxTree_correct` theorems without
    probabilistic key laws or error games.
  - `CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise` and
    `CslibFrontier.Crypto.Computational.RLWE.TFHE.BatchedPBS` treat LWE-to-LWE `pbs`, `mvPBS`, and
    `batchPBS` error games via `tfheEvalKeyLaw` rather than `LWE → RGSW` circuit bootstrapping.
  - `CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitFailure` treats Boolean De Morgan gate
    circuits over `Gates.lean` rather than `PFKS` / `cmuxTree`.
* No computational hardness assumptions, circular-security claims, or runtime certificates are
  involved. No theorem of a cited paper is claimed.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.pfksKeyLaw`: sampling distribution of `PrivFuncKSKey` with uniform masks
  and caller-supplied integer error law via `kskEncrypt`.
* `Cslib.Crypto.RLWE.TFHE.circuitBootKeyLaw`: joint sampling distribution of `CircuitBootKey`
  composing `bkLaw` with two independent `pfksKeyLaw` draws (`-S` and `1`).
* `Cslib.Crypto.RLWE.TFHE.pfksErrLawOfCoeff`: independent coordinate-product integer error law on
  `Fin (n + 1) × Fin ℓ × Fin d` for `PrivFuncKSKey n d q ℓ`.
* `Cslib.Crypto.RLWE.TFHE.circuitBootRGSWErrorGame`: row-wise centered residual-bound failure game
  for `circuitBootstrap`.
* `Cslib.Crypto.RLWE.TFHE.circuitBootCMuxTreeDecodeErrorGame`: `k`-bit encrypted-selector CMux
  tree decoding-failure game over `circuitBootstrap` and `RLWE.cmuxTree`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.toOuterMeasure_pfksKeyLaw_bind_le`: tail union bound for continuations
  sampling a `PrivFuncKSKey` from `pfksKeyLaw`.
* `Cslib.Crypto.RLWE.TFHE.toOuterMeasure_circuitBootKeyLaw_bind_le`: three-tail key union bound
  for continuations sampling a `CircuitBootKey` from `circuitBootKeyLaw`.
* `Cslib.Crypto.RLWE.TFHE.toOuterMeasure_circuitBoot_bind_le`: six-tail union bound for experiments
  sampling `(s_in, S, a_in, e_in, cbk)` via `circuitBootKeyLaw`, leaving a continuation tail
  `δ_rest`.
* `Cslib.Crypto.RLWE.TFHE.toOuterMeasure_circuitBoot_lweKsk_bind_le`: seven-tail union bound for
  experiments sampling `(s_in, S, a_in, e_in, cbk, ksk)` via `circuitBootKeyLaw` and `lweKskLaw`.
* `Cslib.Crypto.RLWE.TFHE.pfksErrLaw_tail_subgaussian_le`: exponential `ℓ_∞` union bound for
  `pfksErrLawOfCoeff` under independent sub-Gaussian coefficient errors.
* `Cslib.Crypto.RLWE.TFHE.succProbability_circuitBootRGSWErrorGame_le`: six-tail union bound on
  `circuitBootRGSWErrorGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_circuitBootRGSWErrorGame_le_of_subgaussian`: exponential
  key-tail specialization of `succProbability_circuitBootRGSWErrorGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_circuitBootRGSWErrorGame_halfModulus_eq_one`: exact
  `= 1` failure of `circuitBootRGSWErrorGame` under a `q / 2` input shift.
* `Cslib.Crypto.RLWE.TFHE.succProbability_circuitBootCMuxTreeDecodeErrorGame_le`: amortized
  shared-key joint failure bound on `circuitBootCMuxTreeDecodeErrorGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_circuitBootCMuxTreeDecodeErrorGame_le_of_subgaussian`:
  exponential key-tail specialization of `succProbability_circuitBootCMuxTreeDecodeErrorGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_circuitBootCMuxTreeDecodeErrorGame_halfModulus_eq_one`:
  exact `= 1` failure of `circuitBootCMuxTreeDecodeErrorGame` when any single selector receives a
  `q / 2` shift landing on a leaf with a distinct message modulo `p`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. PFKS and Circuit-Bootstrapping Key Laws -/

/-- Sampling distribution of a base-`2 ^ b` private functional key-switching key mapping `s_in`
to `outPoly` under `S`: draws uniform masks `(a_m, a_b)` and integer errors `(e_m, e_b)` from
`pfksErrLaw`, and constructs `maskKeys` and `bodyKey` via `kskEncrypt`. -/
@[expose] noncomputable def pfksKeyLaw {n d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q) (outPoly : Negacyclic (ZMod q) d)
    (pfksErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d))) :
    PMF (PrivFuncKSKey n d q ℓ) := do
  let a_m ← PMF.uniformOfFintype (Fin n → Fin ℓ → Negacyclic (ZMod q) d)
  let a_b ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let err ← pfksErrLaw
  pure
    { maskKeys := fun i => kskEncrypt b S (s_in i • outPoly) (a_m i) (err.1 i)
      bodyKey := kskEncrypt b S outPoly a_b err.2 }

/-- Joint sampling distribution of `CircuitBootKey` given RLWE secret `S` and binary LWE secret
`s_in`: draws the RGSW bootstrapping key via `bkLaw` and two independent private functional
key-switching keys `pfksMask` (for `-S`) and `pfksBody` (for `1`) via `pfksKeyLaw`. -/
@[expose] noncomputable def circuitBootKeyLaw {n d q ℓ_br ℓ_pf : ℕ} [NeZero q]
    (b_br b_pf : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d))) :
    PMF (CircuitBootKey n d q ℓ_br ℓ_pf) := do
  let bk ← bkLaw b_br S s_in bkErrLaw
  let pfksMask ← pfksKeyLaw b_pf S S.coeffs (-S) pfksMaskErrLaw
  let pfksBody ← pfksKeyLaw b_pf S S.coeffs 1 pfksBodyErrLaw
  pure ⟨bk, pfksMask, pfksBody⟩

/-- Independent coordinate-product integer error law for `PrivFuncKSKey n d q ℓ`: draws each of the
`(n + 1) * ℓ * d` polynomial coefficients independently from `μ` via `PMF.pi`, mapping indices
`0 .. n - 1` to `maskKeys` and index `n` to `bodyKey`. -/
@[expose] noncomputable def pfksErrLawOfCoeff {n d ℓ : ℕ} {Ω : Type*} [Finite Ω]
    (val : Ω → ℤ) (μ : Fin (n + 1) × Fin ℓ × Fin d → PMF Ω) :
    PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d)) :=
  (PMF.pi μ).map fun ω =>
    ((fun i j => Negacyclic.ofCoeffs fun r => val (ω (i.castSucc, j, r))),
     (fun j => Negacyclic.ofCoeffs fun r => val (ω (Fin.last n, j, r))))

/-- Tail union bound for continuations that sample a `PrivFuncKSKey` from `pfksKeyLaw`. -/
theorem toOuterMeasure_pfksKeyLaw_bind_le {n d q ℓ : ℕ} [NeZero q]
    (b B_pf : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q)
    (outPoly : Negacyclic (ZMod q) d)
    (pfksErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d)))
    (δ_pf δ_rest : ℝ≥0) (ev : Set Bool) (cont : PrivFuncKSKey n d q ℓ → PMF Bool)
    (hpf : pfksErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pf)
    (hgood : ∀ ksk,
      (∃ (e_m : Fin n → Fin ℓ → Negacyclic ℤ d) (e_b : Fin ℓ → Negacyclic ℤ d),
        IsPrivFuncKSK b S s_in outPoly ksk e_m e_b ∧
        (∀ i j r, |(e_m i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(e_b j).coeffs r| ≤ B_pf)) →
      (cont ksk).toOuterMeasure ev ≤ δ_rest) :
    ((pfksKeyLaw b S s_in outPoly pfksErrLaw).bind cont).toOuterMeasure ev ≤ ↑(δ_pf + δ_rest) := by
  rw [ENNReal.coe_add]
  simp only [pfksKeyLaw, pmf_norm]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_m =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_b => ?_
  exact (PMF.toOuterMeasure_bind_le_add pfksErrLaw _ _ ev (δ_rest : ℝ≥0∞) fun err _ herr =>
    hgood _ ⟨err.1, err.2, ⟨fun i => isKSK_kskEncrypt _ _ _ (a_m i) (err.1 i),
      isKSK_kskEncrypt _ _ _ a_b err.2⟩, (not_not.mp herr).1, (not_not.mp herr).2⟩).trans
    (add_le_add hpf le_rfl)

/-- Three-tail union bound for continuations that sample a `CircuitBootKey` from
`circuitBootKeyLaw`. -/
theorem toOuterMeasure_circuitBootKeyLaw_bind_le {n d q ℓ_br ℓ_pf : ℕ} [NeZero q]
    (b_br b_pf B_br B_pf : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (δ_bk δ_pm δ_pb δ_rest : ℝ≥0) (ev : Set Bool)
    (cont : CircuitBootKey n d q ℓ_br ℓ_pf → PMF Bool)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hgood : ∀ cbk,
      (∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
        (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
        (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
        IsCircuitBootKey b_br b_pf s_in S cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
        (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
        (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
        (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
      (cont cbk).toOuterMeasure ev ≤ δ_rest) :
    ((circuitBootKeyLaw b_br b_pf S s_in bkErrLaw pfksMaskErrLaw pfksBodyErrLaw).bind
      cont).toOuterMeasure ev ≤ ↑(δ_bk + δ_pm + δ_pb + δ_rest) := by
  simp only [circuitBootKeyLaw, bkLaw, pmf_norm]
  refine (toOuterMeasure_rgswVec_bind_le b_br B_br S (fun i => if s_in i then 1 else 0) bkErrLaw
    δ_bk (δ_pm + (δ_pb + δ_rest)) ev _ hbk fun bk ⟨e_br0, e_br1, hbk_ek, he_br0, he_br1⟩ =>
    toOuterMeasure_pfksKeyLaw_bind_le b_pf B_pf S S.coeffs (-S) pfksMaskErrLaw δ_pm
      (δ_pb + δ_rest) ev _ hpm fun pfksMask ⟨em0, eb0, hpm_ek, hem0, heb0⟩ =>
    toOuterMeasure_pfksKeyLaw_bind_le b_pf B_pf S S.coeffs 1 pfksBodyErrLaw δ_pb δ_rest ev _ hpb
      fun pfksBody ⟨em1, eb1, hpb_ek, hem1, heb1⟩ =>
    hgood ⟨bk, pfksMask, pfksBody⟩ ⟨e_br0, e_br1, em0, em1, eb0, eb1,
      ⟨hbk_ek, hpm_ek, hpb_ek⟩, he_br0, he_br1, hem0, heb0, hem1, heb1⟩).trans_eq ?_
  congr 1
  ring

/-- Sub-Gaussian `ℓ_∞` union bound for `pfksErrLawOfCoeff`: under independent coordinate error laws
with variance proxy `σ ^ 2`, any coefficient exceeds `B_pf` with probability at most
`(n + 1) * ℓ * d * (2 * exp (-(B_pf + 1)² / (2 * σ²)))`. -/
theorem pfksErrLaw_tail_subgaussian_le {n d ℓ : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (val : Ω → ℤ) (μ : Fin (n + 1) × Fin ℓ × Fin d → PMF Ω) (σ : ℝ≥0) (B_pf : ℕ)
    (hsub : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ idx).toMeasure) :
    (pfksErrLawOfCoeff val μ).toOuterMeasure
        {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
          ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤
      Real.toNNReal (((n + 1) * ℓ * d : ℝ) *
        (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  refine (PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B_pf hsub _ _
    fun ω hω hall => absurd ⟨fun i j r => hall (i.castSucc, j, r),
      fun j r => hall (Fin.last n, j, r)⟩ hω).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_assoc]

/-! ### 2. Shared Sampling and Half-Modulus Helpers -/

/-- Support-membership predicate implies zero outer measure for its complement. -/
private theorem toOuterMeasure_not_le_zero_of_support {α : Type} {μ : PMF α} {P : α → Prop}
    (h : ∀ x ∈ μ.support, P x) : μ.toOuterMeasure {x | ¬ P x} ≤ 0 :=
  (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hx => not_not.mpr (h _ hx)).le

/-- If a game assigns outer measure `0` to `{false}`, its success probability is `1`. -/
private theorem succProbability_eq_one_of_toOuterMeasure_false_le_zero (g : Game)
    (h : (g.toOuterMeasure {false}).toNNReal ≤ 0) : g.succProbability = 1 := by
  rw [PMF.toOuterMeasure_apply_singleton] at h
  exact le_antisymm (Game.succProbability_le_one g)
    (by simpa only [tsub_zero] using Game.one_sub_le_succProbability_of_failProbability_le h)

/-- Six-tail union bound for experiments sampling `(s_in, S, a_in, e_in, cbk)` via
`circuitBootKeyLaw`, leaving an optional continuation tail `δ_rest`. -/
theorem toOuterMeasure_circuitBoot_bind_le {n d q ℓ_br ℓ_pf : ℕ} [NeZero q]
    {α_mask α_in : Type} [Fintype α_mask] [Nonempty α_mask]
    (b_br b_pf B_S B_br B_pf : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (inErrLaw : PMF α_in)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (badSIn : Set (Fin n → Bool)) (badIn : Set α_in)
    (δ_sIn δ_S δ_in δ_bk δ_pm δ_pb δ_rest : ℝ≥0) (ev : Set Bool)
    (cont : (Fin n → Bool) → Negacyclic ℤ d → α_mask → α_in →
      CircuitBootKey n d q ℓ_br ℓ_pf → PMF Bool)
    (hsIn : sInLaw.toOuterMeasure badSIn ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hgood : ∀ s_in S a_in e_in cbk, s_in ∉ badSIn → (∀ r, |S.coeffs r| ≤ (B_S : ℤ)) →
      e_in ∉ badIn →
      (∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
        (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
        (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
        IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
        (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
        (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
        (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
      (cont s_in S a_in e_in cbk).toOuterMeasure ev ≤ δ_rest) :
    ((do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_in ← PMF.uniformOfFintype α_mask
      let e_in ← inErrLaw
      let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw
      cont s_in S a_in e_in cbk).toOuterMeasure ev).toNNReal ≤
      δ_sIn + δ_S + δ_in + δ_bk + δ_pm + δ_pb + δ_rest := by
  have houter :
      (do
        let s_in ← sInLaw
        let S ← sRLWELaw
        let a_in ← PMF.uniformOfFintype α_mask
        let e_in ← inErrLaw
        let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
          pfksBodyErrLaw
        cont s_in S a_in e_in cbk).toOuterMeasure ev ≤
        (δ_sIn : ℝ≥0∞) + δ_S + δ_in + δ_bk + δ_pm + δ_pb + δ_rest := by
    simp only [pmf_norm]
    refine (PMF.toOuterMeasure_bind_le_add sInLaw _ badSIn ev
        (↑(δ_S + (δ_in + (δ_bk + δ_pm + δ_pb + δ_rest)))) fun s_in _ hs_in =>
      (PMF.toOuterMeasure_bind_le_add sRLWELaw _ _ ev
          (↑(δ_in + (δ_bk + δ_pm + δ_pb + δ_rest))) fun S _ hS' =>
        PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
        (PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev
            (↑(δ_bk + δ_pm + δ_pb + δ_rest)) fun e_in _ he_in =>
          toOuterMeasure_circuitBootKeyLaw_bind_le b_br b_pf B_br B_pf (castPoly S) s_in bkErrLaw
            pfksMaskErrLaw pfksBodyErrLaw δ_bk δ_pm δ_pb δ_rest ev _ hbk hpm hpb
            fun cbk hcbk => hgood s_in S a_in e_in cbk hs_in (not_not.mp hS') he_in hcbk).trans
          (ENNReal.coe_add _ _ ▸ add_le_add hin le_rfl)).trans
        (ENNReal.coe_add _ _ ▸ add_le_add hS le_rfl)).trans
      ((add_le_add hsIn le_rfl).trans_eq ?_)
    simp only [ENNReal.coe_add]
    ring
  ennreal_to_nnreal using houter

/-- Seven-tail union bound for experiments sampling `(s_in, S, a_in, e_in)` together with a
`CircuitBootKey` from `circuitBootKeyLaw` and an LWE key-switching key from `lweKskLaw`, and
evaluating a deterministic output `out : ... → β` against an event `ev : Set β`. -/
theorem toOuterMeasure_circuitBoot_lweKsk_bind_le {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero q]
    {β : Type} (b_br b_ks b_pf B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (badSIn : Set (Fin n → Bool)) (badIn : Set ℤ)
    (δ_sIn δ_S δ_in δ_bk δ_pm δ_pb δ_ksk : ℝ≥0) (ev : Set β)
    (out : (Fin n → Bool) → Negacyclic ℤ d → (Fin n → ZMod q) → ℤ →
      CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks → β)
    (hsIn : sInLaw.toOuterMeasure badSIn ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ s_in S a_in e_in cbk ksk, s_in ∉ badSIn → (∀ r, |S.coeffs r| ≤ (B_S : ℤ)) →
      e_in ∉ badIn →
      (∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
        (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
        IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
        (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
        (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
        (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
      (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_ks) →
      out s_in S a_in e_in cbk ksk ∉ ev) :
    (sInLaw.bind fun s_in =>
      sRLWELaw.bind fun S =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun a_in =>
          inErrLaw.bind fun e_in =>
            (circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
              pfksBodyErrLaw).bind fun cbk =>
              (lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw).map fun ksk =>
                out s_in S a_in e_in cbk ksk).toOuterMeasure ev ≤
      ↑(δ_sIn + δ_S + δ_in + δ_bk + δ_pm + δ_pb + δ_ksk) := by
  classical
  let μ := sInLaw.bind fun s_in =>
    sRLWELaw.bind fun S =>
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun a_in =>
        inErrLaw.bind fun e_in =>
          (circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
            pfksBodyErrLaw).bind fun cbk =>
            (lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw).map fun ksk =>
              out s_in S a_in e_in cbk ksk
  have heq : μ.toOuterMeasure ev = (μ.map fun y => decide (y ∈ ev)).toOuterMeasure {true} := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 1
    ext y
    simp
  change μ.toOuterMeasure ev ≤ _
  rw [heq, ← ENNReal.coe_toNNReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
  simp only [μ, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine ENNReal.coe_le_coe.mpr <|
    toOuterMeasure_circuitBoot_bind_le b_br b_pf B_S B_br B_pf sInLaw sRLWELaw inErrLaw bkErrLaw
      pfksMaskErrLaw pfksBodyErrLaw badSIn badIn δ_sIn δ_S δ_in δ_bk δ_pm δ_pb δ_ksk {true} _
      hsIn hS hin hbk hpm hpb fun s_in S a_in e_in cbk hs_in hS' he_in hcbk => by
        rw [← _root_.PMF.bind_pure_comp]
        refine toOuterMeasure_lweKskLaw_bind_le b_ks B_ks (binarySecret q s_in) (castPoly S).coeffs
          kskErrLaw δ_ksk {true} _ hks fun ksk hksk => ?_
        have hnot := hgood s_in S a_in e_in cbk ksk hs_in hS' he_in hcbk hksk
        simp only [Function.comp_def, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
          decide_eq_true_eq, hnot, ↓reduceIte, le_rfl]

/-- Adding the half-modulus shift `q / 2` to a quarter-modulus encoding `±(q / 4) + e` flips `bit`
to `!bit` modulo `q` with shifted integer error `|v'| ≤ |e| + 2`. -/
private theorem quarterModulus_add_halfModulus_eq (q : ℕ) (bit : Bool) (e : ℤ) :
    ∃ v' : ℤ,
      (if bit then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) +
        ((e + ((q / 2 : ℕ) : ℤ) : ℤ) : ZMod q) =
      (if !bit then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (v' : ZMod q) ∧
      |v'| ≤ |e| + 2 := by
  cases bit
  · refine ⟨e + ((q / 2 - 2 * (q / 4) : ℕ) : ℤ), ?_, ?_⟩
    · have hle : 2 * (q / 4) ≤ q / 2 := by omega
      have hcast : ((q / 2 : ℕ) : ZMod q) =
          ((2 * (q / 4) : ℕ) : ZMod q) + ((q / 2 - 2 * (q / 4) : ℕ) : ZMod q) := by
        rw [← Nat.cast_add, Nat.add_sub_cancel' hle]
      simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, Int.cast_add, Int.cast_natCast,
        hcast, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · have hbd : q / 2 - 2 * (q / 4) ≤ 1 := by omega
      have := abs_add_le e ((q / 2 - 2 * (q / 4) : ℕ) : ℤ)
      rw [abs_of_nonneg (Int.natCast_nonneg _)] at this
      omega
  · refine ⟨e - ((q - 2 * (q / 4) - q / 2 : ℕ) : ℤ), ?_, ?_⟩
    · have hle : 2 * (q / 4) + q / 2 ≤ q := by omega
      have hsum : ((2 * (q / 4) : ℕ) : ZMod q) + ((q / 2 : ℕ) : ZMod q) +
          ((q - 2 * (q / 4) - q / 2 : ℕ) : ZMod q) = 0 := by
        rw [← Nat.cast_add, ← Nat.cast_add, show 2 * (q / 4) + q / 2 + (q - 2 * (q / 4) - q / 2) =
          q by omega, ZMod.natCast_self]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_sub,
        Int.cast_natCast]
      have hsum' : (2 : ZMod q) * ((q / 4 : ℕ) : ZMod q) + ((q / 2 : ℕ) : ZMod q) +
          ((q - 2 * (q / 4) - q / 2 : ℕ) : ZMod q) = 0 := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsum
      linear_combination hsum'
    · have hbd : q - 2 * (q / 4) - q / 2 ≤ 2 := by omega
      have := abs_sub e ((q - 2 * (q / 4) - q / 2 : ℕ) : ℤ)
      rw [abs_of_nonneg (Int.natCast_nonneg _)] at this
      omega

/-! ### 3. Circuit-Bootstrapping RGSW Error Game -/

/-- Row-wise centered residual-bound failure game for `circuitBootstrap`: samples binary LWE secret
`s_in`, integer RLWE secret `S`, uniform LWE mask `a_in`, input error `e_in`, and circuit
bootstrapping key `cbk` from `circuitBootKeyLaw`; encrypts `bit` at `±(q / 4) + e_in`, runs
`circuitBootstrap`, and reports `true` iff any `maskPart` or `bodyPart` row has a centered phase
residual under `castPoly S` exceeding `B_out`. -/
@[expose] noncomputable def circuitBootRGSWErrorGame {n d ℓ_br ℓ_pf : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (b_br b_pf b_out ℓ_out B_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (bit : Bool) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
  let ct := lweEncrypt (binarySecret q s_in) a_in
    ((if bit then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (e_in : ZMod q))
  let rgsw := circuitBootstrap b_br b_pf b_out ℓ_out cbk ct
  let msg : Negacyclic (ZMod q) d := if bit then 1 else 0
  pure (decide (∃ (j : Fin ℓ_out) (r : Fin d),
    (B_out : ℤ) < |(((rgsw.maskPart j).phase (castPoly S) -
      (2 ^ (j.val * b_out) : ZMod q) • (-msg * castPoly S)).coeffs r).valMinAbs| ∨
    (B_out : ℤ) < |(((rgsw.bodyPart j).phase (castPoly S) -
      (2 ^ (j.val * b_out) : ZMod q) • msg).coeffs r).valMinAbs|))

/-- Six-tail union bound on `circuitBootRGSWErrorGame`: for odd `q`, gadget coverage (`hq_br`,
`hq_pf`), quarter-modulus margin `d * (4 * B_in + q % 4) + q * (1 + W) < d * q`, and
`circuitBootNoiseBound ... ≤ B_out`, the probability that any row residual exceeds `B_out` is at
most `δ_sIn + δ_S + δ_in + δ_bk + δ_pm + δ_pb`. -/
theorem succProbability_circuitBootRGSWErrorGame_le {n d q ℓ_br ℓ_pf : ℕ} [NeZero d] [NeZero q]
    (b_br b_pf b_out ℓ_out B_out W B_S B_in B_br B_pf : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (bit : Bool) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hmargin : d * (4 * B_in + q % 4) + q * (1 + W) < d * q)
    (hB : circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf ≤ B_out)
    (δ_sIn δ_S δ_in δ_bk δ_pm δ_pb : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb) :
    (circuitBootRGSWErrorGame q b_br b_pf b_out ℓ_out B_out sInLaw sRLWELaw inErrLaw bkErrLaw
      pfksMaskErrLaw pfksBodyErrLaw bit).succProbability ≤
      δ_sIn + δ_S + δ_in + δ_bk + δ_pm + δ_pb := by
  change ((circuitBootRGSWErrorGame q b_br b_pf b_out ℓ_out B_out sInLaw sRLWELaw inErrLaw bkErrLaw
    pfksMaskErrLaw pfksBodyErrLaw bit) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine (toOuterMeasure_circuitBoot_bind_le b_br b_pf B_S B_br B_pf sInLaw sRLWELaw inErrLaw
    bkErrLaw pfksMaskErrLaw pfksBodyErrLaw _ _ δ_sIn δ_S δ_in δ_bk δ_pm δ_pb 0 {true} _
    hsIn hS hin hbk hpm hpb fun s_in S a_in e_in cbk hs_in hS' he_in
      ⟨e_br0, e_br1, em0, em1, eb0, eb1, hcbk, he_br0, he_br1, hem0, heb0, hem1, heb1⟩ =>
      ?_).trans_eq (add_zero _)
  have hW : BitString.weight s_in ≤ W := not_not.mp hs_in
  have hE : |e_in| ≤ B_in := not_not.mp he_in
  set ct := lweEncrypt (binarySecret q s_in) a_in
    ((if bit then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (e_in : ZMod q))
  set rgsw := circuitBootstrap b_br b_pf b_out ℓ_out cbk ct
  obtain ⟨e₀, e₁, hrgsw, he₀, he₁⟩ := isRGSW_circuitBootstrap b_br b_pf b_out ℓ_out B_S B_br B_pf
    B_in hq_odd hq_br hq_pf s_in S hS' cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1
    hem0 heb0 hem1 heb1 ct bit e_in (phase_lweEncrypt _ _ _) hE
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hW 1)) _)
      hmargin)
  have hno : ¬ ∃ (j : Fin ℓ_out) (r : Fin d),
      (B_out : ℤ) < |(((rgsw.maskPart j).phase (castPoly S) -
        (2 ^ (j.val * b_out) : ZMod q) •
          (-(if bit then 1 else 0) * castPoly S)).coeffs r).valMinAbs| ∨
      (B_out : ℤ) < |(((rgsw.bodyPart j).phase (castPoly S) -
        (2 ^ (j.val * b_out) : ZMod q) •
          (if bit then 1 else 0 : Negacyclic (ZMod q) d)).coeffs r).valMinAbs| := by
    rintro ⟨j, r, hm | hb⟩
    · rw [hrgsw.1 j, add_sub_cancel_left, coeffs_mapPoly, Int.coe_castRingHom] at hm
      exact not_lt_of_ge ((ZMod.abs_valMinAbs_intCast_le _).trans
        ((he₀ j r).trans (Int.ofNat_le.mpr hB))) hm
    · rw [hrgsw.2 j, add_sub_cancel_left, coeffs_mapPoly, Int.coe_castRingHom] at hb
      exact not_lt_of_ge ((ZMod.abs_valMinAbs_intCast_le _).trans
        ((he₁ j r).trans (Int.ofNat_le.mpr hB))) hb
  dsimp only
  rw [show (pure (decide _) : PMF Bool) = PMF.pure false from
    congrArg PMF.pure (decide_eq_false hno)]
  simp

/-- Exponential key-tail specialization of `succProbability_circuitBootRGSWErrorGame_le` for
independent sub-Gaussian `bk`, `pfksMask`, and `pfksBody` coefficient laws with variance proxies
`σ_bk ^ 2`, `σ_pm ^ 2`, and `σ_pb ^ 2`. -/
theorem succProbability_circuitBootRGSWErrorGame_le_of_subgaussian {n d q ℓ_br ℓ_pf : ℕ}
    [NeZero d] [NeZero q] {Ω_bk Ω_pm Ω_pb : Type*}
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    (b_br b_pf b_out ℓ_out B_out W B_S B_in B_br B_pf : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (hsub_bk : ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (bit : Bool) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hmargin : d * (4 * B_in + q % 4) + q * (1 + W) < d * q)
    (hB : circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf ≤ B_out)
    (δ_sIn δ_S δ_in : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (circuitBootRGSWErrorGame q b_br b_pf b_out ℓ_out B_out sInLaw sRLWELaw inErrLaw
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb) bit).succProbability ≤
      δ_sIn + δ_S + δ_in +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) :=
  succProbability_circuitBootRGSWErrorGame_le b_br b_pf b_out ℓ_out B_out W B_S B_in B_br B_pf
    sInLaw sRLWELaw inErrLaw _ _ _ bit hq_odd hq_br hq_pf hmargin hB δ_sIn δ_S δ_in _ _ _
    hsIn hS hin
    (bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_br hsub_bk)
    (pfksErrLaw_tail_subgaussian_le val_pm μ_pm σ_pm B_pf hsub_pm)
    (pfksErrLaw_tail_subgaussian_le val_pb μ_pb σ_pb B_pf hsub_pb)

/-- Exact `= 1` failure of `circuitBootRGSWErrorGame` under a half-modulus input shift: when
`errLaw` is supported on `[-B_in, B_in]`, shifting it by `q / 2` flips `bit` to `!bit` under the
shifted margin `d * (4 * (B_in + 2) + q % 4) + q * (1 + W) < d * q`. Whenever some gadget row
`j₀ : Fin ℓ_out` satisfies
`B_out + circuitBootNoiseBound ... < |((2 ^ (j₀.val * b_out) : ZMod q).valMinAbs)|`,
the `bodyPart j₀` residual at coefficient `0` always exceeds `B_out`, forcing failure probability
`1`. -/
theorem succProbability_circuitBootRGSWErrorGame_halfModulus_eq_one {n d q ℓ_br ℓ_pf : ℕ}
    [NeZero d] [NeZero q] (b_br b_pf b_out ℓ_out B_out W B_S B_in B_br B_pf : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (errLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (bit : Bool) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (herr_supp : ∀ e ∈ errLaw.support, |e| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hmargin : d * (4 * (B_in + 2) + q % 4) + q * (1 + W) < d * q)
    (hj₀ : ∃ j₀ : Fin ℓ_out,
      ((B_out + circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf : ℕ) : ℤ) <
        |((2 ^ (j₀.val * b_out) : ZMod q).valMinAbs)|) :
    (circuitBootRGSWErrorGame q b_br b_pf b_out ℓ_out B_out sInLaw sRLWELaw
      (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
      bit).succProbability = 1 := by
  refine succProbability_eq_one_of_toOuterMeasure_false_le_zero _ <|
    (toOuterMeasure_circuitBoot_bind_le b_br b_pf B_S B_br B_pf sInLaw sRLWELaw
      (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
      {s | ¬ BitString.weight s ≤ W} {e | ¬ ∃ e₀, |e₀| ≤ (B_in : ℤ) ∧ e = e₀ + ((q / 2 : ℕ) : ℤ)}
      0 0 0 0 0 0 0 {false} _ (toOuterMeasure_not_le_zero_of_support hsIn_supp)
      (toOuterMeasure_not_le_zero_of_support hS_supp)
      (toOuterMeasure_not_le_zero_of_support fun e he => by
        obtain ⟨e₀, he₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
        exact ⟨e₀, herr_supp e₀ he₀, rfl⟩)
      (toOuterMeasure_not_le_zero_of_support hbk_supp)
      (toOuterMeasure_not_le_zero_of_support hpm_supp)
      (toOuterMeasure_not_le_zero_of_support hpb_supp)
      fun s_in S a_in e_in cbk hs_in hS' he_in
        ⟨e_br0, e_br1, em0, em1, eb0, eb1, hcbk, he_br0, he_br1, hem0, heb0, hem1, heb1⟩ =>
        ?_).trans_eq (by simp)
  obtain ⟨e₀, he₀_bd, rfl⟩ := not_not.mp he_in
  obtain ⟨v', hv'_eq, hv'_bd⟩ := quarterModulus_add_halfModulus_eq q bit e₀
  have hW : BitString.weight s_in ≤ W := not_not.mp hs_in
  set ct := lweEncrypt (binarySecret q s_in) a_in
    ((if bit then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) +
      ((e₀ + ((q / 2 : ℕ) : ℤ) : ℤ) : ZMod q))
  set rgsw := circuitBootstrap b_br b_pf b_out ℓ_out cbk ct
  obtain ⟨_, e₁, hrgsw, _, he₁⟩ := isRGSW_circuitBootstrap b_br b_pf b_out ℓ_out B_S B_br B_pf
    (B_in + 2) hq_odd hq_br hq_pf s_in S hS' cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1
    hem0 heb0 hem1 heb1 ct (!bit) v' (by rw [phase_lweEncrypt, hv'_eq])
    (by
      push_cast
      linarith)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hW 1)) _)
      hmargin)
  obtain ⟨j₀, hj₀_lt⟩ := hj₀
  set x : ZMod q := (2 ^ (j₀.val * b_out) : ZMod q)
  have hres : (((rgsw.bodyPart j₀).phase (castPoly S) -
      x • (if bit then 1 else 0 : Negacyclic (ZMod q) d)).coeffs 0) =
      (if bit then -x else x) + ((e₁ j₀).coeffs 0 : ZMod q) := by
    rw [hrgsw.2 j₀]
    cases bit <;>
      simp [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Negacyclic.coeffs_one,
        coeffs_mapPoly, x, sub_eq_add_neg, add_comm]
  have htri := Cslib.ForMathlib.ZMod.abs_valMinAbs_sub_le
    ((if bit then -x else x) + ((e₁ j₀).coeffs 0 : ZMod q)) ((e₁ j₀).coeffs 0 : ZMod q)
  rw [add_sub_cancel_right] at htri
  have hx_le : |x.valMinAbs| ≤ |(if bit then -x else x).valMinAbs| := by
    cases bit
    · exact le_rfl
    · simpa using Cslib.ForMathlib.ZMod.abs_valMinAbs_sub_le (0 : ZMod q) (-x)
  have he₁_abs : |((e₁ j₀).coeffs 0 : ZMod q).valMinAbs| ≤
      circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf :=
    (ZMod.abs_valMinAbs_intCast_le _).trans (he₁ j₀ 0)
  have hgt : (B_out : ℤ) < |(((rgsw.bodyPart j₀).phase (castPoly S) -
      x • (if bit then 1 else 0 : Negacyclic (ZMod q) d)).coeffs 0).valMinAbs| := by
    rw [hres]
    push_cast at hj₀_lt
    linarith
  dsimp only
  rw [show (pure (decide _) : PMF Bool) = PMF.pure true from
    congrArg PMF.pure (decide_eq_true ⟨j₀, 0, Or.inr hgt⟩)]
  simp

/-! ### 4. Encrypted-Selector CMux-Tree Decoding-Error Game -/

/-- End-to-end decoding-error game for a depth-`k` encrypted-selector CMux tree driven by
`circuitBootstrap`: samples binary LWE secret `s_in`, integer RLWE secret `S`, `k` independent
uniform LWE masks and selector input errors (`PMF.piFin inErrLaws`), one shared `CircuitBootKey`
from `circuitBootKeyLaw`, and `2 ^ k` noisy RLWE leaf ciphertexts encrypting `leafMsgs` scaled by
`q / p`; evaluates `cmuxTree` and reports whether `ZMod.modulusSwitch p` at coefficient `idx`
differs from `outMsg`. -/
@[expose] noncomputable def circuitBootCMuxTreeDecodeErrorGame {n d ℓ_br ℓ_pf k p : ℕ}
    [NeZero d] (q : ℕ) [NeZero q] (b_br b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (inErrLaws : Fin k → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (leafErrLaw : PMF (Fin (2 ^ k) → Negacyclic ℤ d))
    (leafMsgs : Fin (2 ^ k) → Negacyclic ℤ d) (bits : BitString k)
    (idx : Fin d) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_sel ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
  let e_sel ← PMF.piFin inErrLaws
  let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
  let a_leaf ← PMF.uniformOfFintype (Fin (2 ^ k) → Negacyclic (ZMod q) d)
  let e_leaf ← leafErrLaw
  let sels (lvl : Fin k) := lweEncrypt (binarySecret q s_in) (a_sel lvl)
    ((if bits lvl then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) +
      (e_sel lvl : ZMod q))
  let leaves (j : Fin (2 ^ k)) : Ciphertext d q :=
    ⟨a_leaf j, a_leaf j * castPoly S + ((q / p : ℕ) : ZMod q) • castPoly (leafMsgs j) +
      castPoly (e_leaf j)⟩
  let res := cmuxTree b_out ℓ_out k
    (fun lvl => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels lvl)) leaves
  pure (decide (ZMod.modulusSwitch p ((res.phase (castPoly S)).coeffs idx) ≠ outMsg))

/-- Shared leaf-encryption bind step for `circuitBootCMuxTreeDecodeErrorGame`: given valid
bootstrapped selectors for `bits`, if the selected leaf `jStar = BitString.equivFin k bits`
has message bound `B_M`, leaf noise tail `δ_leaf`, and decoding budget `hbudget`, then any event
`ev` excluding `decide (((leafMsgs jStar).coeffs idx : ZMod p) ≠ outMsg)` has outer measure at most
`δ_leaf`. -/
private theorem toOuterMeasure_cmuxTree_leaf_bind_le {d q k p : ℕ} [NeZero q]
    (b_out ℓ_out B_rgsw B_M B_leaf : ℕ) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (S : Negacyclic ℤ d) (bits : BitString k) (sel : Fin k → RGSWCiphertext d q ℓ_out)
    (e₀ e₁ : Fin k → Fin ℓ_out → Negacyclic ℤ d)
    (hrgsw : ∀ lvl, IsRGSW b_out (castPoly S) (if bits lvl then 1 else 0) (sel lvl) (e₀ lvl)
      (e₁ lvl))
    (he₀ : ∀ lvl j r, |(e₀ lvl j).coeffs r| ≤ B_rgsw)
    (he₁ : ∀ lvl j r, |(e₁ lvl j).coeffs r| ≤ B_rgsw)
    (leafErrLaw : PMF (Fin (2 ^ k) → Negacyclic ℤ d))
    (leafMsgs : Fin (2 ^ k) → Negacyclic ℤ d) (idx : Fin d) (outMsg : ZMod p)
    (hM : |(leafMsgs (BitString.equivFin k bits)).coeffs idx| ≤ B_M)
    (hbudget : 2 * (p * (B_leaf + k * (2 * ℓ_out * d * (2 ^ b_out - 1) * B_rgsw)) +
      (q % p) * B_M) < q)
    (δ_leaf : ℝ≥0) (ev : Set Bool)
    (hleaf : leafErrLaw.toOuterMeasure
      {e | ¬ |(e (BitString.equivFin k bits)).coeffs idx| ≤ (B_leaf : ℤ)} ≤ δ_leaf)
    (hev : decide (((leafMsgs (BitString.equivFin k bits)).coeffs idx : ZMod p) ≠ outMsg) ∉ ev) :
    ((do
      let a_leaf ← PMF.uniformOfFintype (Fin (2 ^ k) → Negacyclic (ZMod q) d)
      let e_leaf ← leafErrLaw
      let leaves (j : Fin (2 ^ k)) : Ciphertext d q :=
        ⟨a_leaf j, a_leaf j * castPoly S + ((q / p : ℕ) : ZMod q) • castPoly (leafMsgs j) +
          castPoly (e_leaf j)⟩
      let res := cmuxTree b_out ℓ_out k sel leaves
      pure (decide (ZMod.modulusSwitch p ((res.phase (castPoly S)).coeffs idx) ≠
        outMsg))).toOuterMeasure ev) ≤ (δ_leaf : ℝ≥0∞) := by
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_leaf =>
    (PMF.toOuterMeasure_bind_le_add leafErrLaw _ _ ev 0 fun e_leaf _ he_leaf => ?_).trans
      (by simpa only [add_zero] using hleaf)
  let leaves (j : Fin (2 ^ k)) : Ciphertext d q :=
    ⟨a_leaf j, a_leaf j * castPoly S + ((q / p : ℕ) : ZMod q) • castPoly (leafMsgs j) +
      castPoly (e_leaf j)⟩
  have hleaf_ph : (leaves (BitString.equivFin k bits)).phase (castPoly S) =
      ((q / p : ℕ) : ZMod q) • castPoly (leafMsgs (BitString.equivFin k bits)) +
      castPoly (e_leaf (BitString.equivFin k bits)) := by
    simp [leaves, Ciphertext.phase, add_assoc]
  have hdec := rgswScaledDecryptCorrect_cmuxTree b_out ℓ_out B_rgsw B_M B_leaf k hq_out
    (castPoly S) bits sel e₀ e₁ hrgsw he₀ he₁ leaves (leafMsgs (BitString.equivFin k bits))
    (e_leaf (BitString.equivFin k bits)) idx hleaf_ph hM (not_not.mp he_leaf) hbudget
  dsimp only
  rw [hdec, show (pure (decide _) : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply]
  simp only [hev, ↓reduceIte, le_rfl]

/-- Amortized shared-key union bound on `circuitBootCMuxTreeDecodeErrorGame`: for odd `q`, gadget
coverage (`hq_br`, `hq_pf`, `hq_out`), per-selector quarter-modulus margins `hmargin`, selected-leaf
message bound and residue (`hM`, `hmod`), and the CMux-tree decoding budget `hbudget`, the failure
probability is at most `δ_sIn + δ_S + δ_bk + δ_pm + δ_pb + δ_leaf + ∑ lvl, δ_in lvl`, paying the
shared secret and `CircuitBootKey` tails once across all `k` selectors. -/
theorem succProbability_circuitBootCMuxTreeDecodeErrorGame_le {n d q ℓ_br ℓ_pf k p : ℕ}
    [NeZero d] [NeZero q] (b_br b_pf b_out ℓ_out W B_S : ℕ) (B_in : Fin k → ℕ)
    (B_br B_pf B_M B_leaf : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (inErrLaws : Fin k → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (leafErrLaw : PMF (Fin (2 ^ k) → Negacyclic ℤ d))
    (leafMsgs : Fin (2 ^ k) → Negacyclic ℤ d) (bits : BitString k)
    (idx : Fin d) (outMsg : ZMod p) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : ∀ lvl : Fin k, d * (4 * B_in lvl + q % 4) + q * (1 + W) < d * q)
    (hM : |(leafMsgs (BitString.equivFin k bits)).coeffs idx| ≤ B_M)
    (hmod : ((leafMsgs (BitString.equivFin k bits)).coeffs idx : ZMod p) = outMsg)
    (hbudget : 2 * (p * (B_leaf + k * (2 * ℓ_out * d * (2 ^ b_out - 1) *
      circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf)) + (q % p) * B_M) < q)
    (δ_sIn δ_S : ℝ≥0) (δ_in : Fin k → ℝ≥0) (δ_bk δ_pm δ_pb δ_leaf : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : ∀ lvl, (inErrLaws lvl).toOuterMeasure {e | ¬ |e| ≤ (B_in lvl : ℤ)} ≤ δ_in lvl)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hleaf : leafErrLaw.toOuterMeasure
      {e | ¬ |(e (BitString.equivFin k bits)).coeffs idx| ≤ (B_leaf : ℤ)} ≤ δ_leaf) :
    (circuitBootCMuxTreeDecodeErrorGame q b_br b_pf b_out ℓ_out sInLaw sRLWELaw inErrLaws
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw leafErrLaw leafMsgs bits idx outMsg).succProbability ≤
      δ_sIn + δ_S + δ_bk + δ_pm + δ_pb + δ_leaf + ∑ lvl : Fin k, δ_in lvl := by
  change ((circuitBootCMuxTreeDecodeErrorGame q b_br b_pf b_out ℓ_out sInLaw sRLWELaw inErrLaws
    bkErrLaw pfksMaskErrLaw pfksBodyErrLaw leafErrLaw leafMsgs bits idx outMsg) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  have hin_all : (PMF.piFin inErrLaws).toOuterMeasure {e | ∃ lvl, ¬ |e lvl| ≤ (B_in lvl : ℤ)} ≤
      ((∑ lvl : Fin k, δ_in lvl : ℝ≥0) : ℝ≥0∞) :=
    (PMF.toOuterMeasure_piFin_exists_le inErrLaws fun lvl =>
      {e | ¬ |e| ≤ (B_in lvl : ℤ)}).trans <| by
        push_cast
        exact Finset.sum_le_sum fun lvl _ => hin lvl
  refine (toOuterMeasure_circuitBoot_bind_le b_br b_pf B_S B_br B_pf sInLaw sRLWELaw
    (PMF.piFin inErrLaws) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw _
    {e | ∃ lvl, ¬ |e lvl| ≤ (B_in lvl : ℤ)} δ_sIn δ_S (∑ lvl : Fin k, δ_in lvl) δ_bk δ_pm δ_pb
    δ_leaf {true} _ hsIn hS hin_all hbk hpm hpb
    fun s_in S a_sel e_sel cbk hs_in hS' he_sel
      ⟨e_br0, e_br1, em0, em1, eb0, eb1, hcbk, he_br0, he_br1, hem0, heb0, hem1, heb1⟩ =>
      ?_).trans_eq (by ring)
  have hW : BitString.weight s_in ≤ W := not_not.mp hs_in
  let sels (lvl : Fin k) : LWECiphertext n q := lweEncrypt (binarySecret q s_in) (a_sel lvl)
    ((if bits lvl then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) +
      (e_sel lvl : ZMod q))
  have hboot (lvl : Fin k) := isRGSW_circuitBootstrap b_br b_pf b_out ℓ_out B_S B_br B_pf
    (B_in lvl) hq_odd hq_br hq_pf s_in S hS' cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1
    hem0 heb0 hem1 heb1 (sels lvl) (bits lvl) (e_sel lvl) (phase_lweEncrypt _ _ _)
    (not_not.mp (not_exists.mp he_sel lvl))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hW 1)) _)
      (hmargin lvl))
  choose e₀ e₁ hrgsw he₀ he₁ using hboot
  exact toOuterMeasure_cmuxTree_leaf_bind_le b_out ℓ_out
    (circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) B_M B_leaf hq_out S bits _ e₀ e₁
    hrgsw he₀ he₁ leafErrLaw leafMsgs idx outMsg hM hbudget δ_leaf {true} hleaf (by simp [hmod])

/-- Exponential key-tail specialization of
`succProbability_circuitBootCMuxTreeDecodeErrorGame_le` for independent sub-Gaussian `bk`,
`pfksMask`, and `pfksBody` coefficient laws with variance proxies `σ_bk ^ 2`, `σ_pm ^ 2`, and
`σ_pb ^ 2`. -/
theorem succProbability_circuitBootCMuxTreeDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_pf k p : ℕ} [NeZero d] [NeZero q] {Ω_bk Ω_pm Ω_pb : Type*}
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    (b_br b_pf b_out ℓ_out W B_S : ℕ) (B_in : Fin k → ℕ) (B_br B_pf B_M B_leaf : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (inErrLaws : Fin k → PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (hsub_bk : ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (leafErrLaw : PMF (Fin (2 ^ k) → Negacyclic ℤ d))
    (leafMsgs : Fin (2 ^ k) → Negacyclic ℤ d) (bits : BitString k)
    (idx : Fin d) (outMsg : ZMod p) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : ∀ lvl : Fin k, d * (4 * B_in lvl + q % 4) + q * (1 + W) < d * q)
    (hM : |(leafMsgs (BitString.equivFin k bits)).coeffs idx| ≤ B_M)
    (hmod : ((leafMsgs (BitString.equivFin k bits)).coeffs idx : ZMod p) = outMsg)
    (hbudget : 2 * (p * (B_leaf + k * (2 * ℓ_out * d * (2 ^ b_out - 1) *
      circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf)) + (q % p) * B_M) < q)
    (δ_sIn δ_S : ℝ≥0) (δ_in : Fin k → ℝ≥0) (δ_leaf : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : ∀ lvl, (inErrLaws lvl).toOuterMeasure {e | ¬ |e| ≤ (B_in lvl : ℤ)} ≤ δ_in lvl)
    (hleaf : leafErrLaw.toOuterMeasure
      {e | ¬ |(e (BitString.equivFin k bits)).coeffs idx| ≤ (B_leaf : ℤ)} ≤ δ_leaf) :
    (circuitBootCMuxTreeDecodeErrorGame q b_br b_pf b_out ℓ_out sInLaw sRLWELaw inErrLaws
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb) leafErrLaw leafMsgs bits idx outMsg).succProbability ≤
      δ_sIn + δ_S +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        δ_leaf + ∑ lvl : Fin k, δ_in lvl :=
  succProbability_circuitBootCMuxTreeDecodeErrorGame_le b_br b_pf b_out ℓ_out W B_S B_in B_br B_pf
    B_M B_leaf sInLaw sRLWELaw inErrLaws _ _ _ leafErrLaw leafMsgs bits idx outMsg hq_odd hq_br
    hq_pf hq_out hmargin hM hmod hbudget δ_sIn δ_S δ_in _ _ _ δ_leaf hsIn hS hin
    (bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_br hsub_bk)
    (pfksErrLaw_tail_subgaussian_le val_pm μ_pm σ_pm B_pf hsub_pm)
    (pfksErrLaw_tail_subgaussian_le val_pb μ_pb σ_pb B_pf hsub_pb) hleaf

/-- Exact `= 1` failure of `circuitBootCMuxTreeDecodeErrorGame` under a single-selector
half-modulus shift: when selector `lvl₀ : Fin k` has input error `err₀.map (· + q / 2)` (flipping
`bits lvl₀` to `!bits lvl₀` under `hmargin₀`), all remaining selectors stay within `B_in`, and the
flipped leaf `jAlt = BitString.equivFin k (Function.update bits lvl₀ (!bits lvl₀))` satisfies
`((leafMsgs jAlt).coeffs idx : ZMod p) ≠ outMsg` with bounded leaf noise and decoding budget,
`circuitBootCMuxTreeDecodeErrorGame` fails with probability `1`. -/
theorem succProbability_circuitBootCMuxTreeDecodeErrorGame_halfModulus_eq_one
    {n d q ℓ_br ℓ_pf k p : ℕ} [NeZero d] [NeZero q] (b_br b_pf b_out ℓ_out W B_S : ℕ)
    (B_in : Fin k → ℕ) (B_br B_pf B_M B_leaf : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (inErrLaws : Fin k → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (leafErrLaw : PMF (Fin (2 ^ k) → Negacyclic ℤ d))
    (leafMsgs : Fin (2 ^ k) → Negacyclic ℤ d) (bits : BitString k)
    (idx : Fin d) (outMsg : ZMod p) (lvl₀ : Fin k) (err₀ : PMF ℤ)
    (hlvl₀ : inErrLaws lvl₀ = err₀.map (· + ((q / 2 : ℕ) : ℤ)))
    (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (herr₀_supp : ∀ e ∈ err₀.support, |e| ≤ (B_in lvl₀ : ℤ))
    (hother_supp : ∀ lvl ≠ lvl₀, ∀ e ∈ (inErrLaws lvl).support, |e| ≤ (B_in lvl : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hleaf_supp : ∀ e ∈ leafErrLaw.support,
      |(e (BitString.equivFin k (Function.update bits lvl₀ (!bits lvl₀)))).coeffs idx| ≤
        (B_leaf : ℤ))
    (hmargin₀ : d * (4 * (B_in lvl₀ + 2) + q % 4) + q * (1 + W) < d * q)
    (hmargin_other : ∀ lvl ≠ lvl₀, d * (4 * B_in lvl + q % 4) + q * (1 + W) < d * q)
    (hM_alt : |(leafMsgs (BitString.equivFin k
      (Function.update bits lvl₀ (!bits lvl₀)))).coeffs idx| ≤ B_M)
    (hne_alt : ((leafMsgs (BitString.equivFin k
      (Function.update bits lvl₀ (!bits lvl₀)))).coeffs idx : ZMod p) ≠ outMsg)
    (hbudget : 2 * (p * (B_leaf + k * (2 * ℓ_out * d * (2 ^ b_out - 1) *
      circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf)) + (q % p) * B_M) < q) :
    (circuitBootCMuxTreeDecodeErrorGame q b_br b_pf b_out ℓ_out sInLaw sRLWELaw inErrLaws
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw leafErrLaw leafMsgs bits idx outMsg).succProbability =
      1 := by
  let bits' : BitString k := Function.update bits lvl₀ (!bits lvl₀)
  let goodSel (e : Fin k → ℤ) : Prop :=
    (∃ e₀, |e₀| ≤ (B_in lvl₀ : ℤ) ∧ e lvl₀ = e₀ + ((q / 2 : ℕ) : ℤ)) ∧
      ∀ lvl ≠ lvl₀, |e lvl| ≤ (B_in lvl : ℤ)
  refine succProbability_eq_one_of_toOuterMeasure_false_le_zero _ <|
    (toOuterMeasure_circuitBoot_bind_le b_br b_pf B_S B_br B_pf sInLaw sRLWELaw
      (PMF.piFin inErrLaws) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
      {s | ¬ BitString.weight s ≤ W} {e | ¬ goodSel e} 0 0 0 0 0 0 0 {false} _
      (toOuterMeasure_not_le_zero_of_support hsIn_supp)
      (toOuterMeasure_not_le_zero_of_support hS_supp)
      (toOuterMeasure_not_le_zero_of_support fun e he => by
        have hmem := (PMF.mem_support_piFin_iff inErrLaws e).mp he
        refine ⟨?_, fun lvl hne => hother_supp lvl hne _ (hmem lvl)⟩
        obtain ⟨e₀, he₀, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp (hlvl₀ ▸ hmem lvl₀)
        exact ⟨e₀, herr₀_supp e₀ he₀, heq.symm⟩)
      (toOuterMeasure_not_le_zero_of_support hbk_supp)
      (toOuterMeasure_not_le_zero_of_support hpm_supp)
      (toOuterMeasure_not_le_zero_of_support hpb_supp)
      fun s_in S a_sel e_sel cbk hs_in hS' he_sel
        ⟨e_br0, e_br1, em0, em1, eb0, eb1, hcbk, he_br0, he_br1, hem0, heb0, hem1, heb1⟩ =>
        ?_).trans_eq (by simp)
  have hW : BitString.weight s_in ≤ W := not_not.mp hs_in
  obtain ⟨⟨e₀, he₀_bd, he₀_eq⟩, hrest⟩ := not_not.mp he_sel
  let sels (lvl : Fin k) : LWECiphertext n q := lweEncrypt (binarySecret q s_in) (a_sel lvl)
    ((if bits lvl then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (e_sel lvl : ZMod q))
  let B_eff (lvl : Fin k) : ℕ := if lvl = lvl₀ then B_in lvl + 2 else B_in lvl
  have hsel (lvl : Fin k) : ∃ v' : ℤ,
      (sels lvl).phase (binarySecret q s_in) =
        (if bits' lvl then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (v' : ZMod q) ∧
      |v'| ≤ (B_eff lvl : ℤ) ∧
      d * (4 * B_eff lvl + q % 4) + q * (1 + BitString.weight s_in) < d * q := by
    by_cases hl : lvl = lvl₀
    · subst hl
      obtain ⟨v', hv'_eq, hv'_bd⟩ := quarterModulus_add_halfModulus_eq q (bits lvl) e₀
      refine ⟨v', by simp only [sels, bits', Function.update_self, phase_lweEncrypt, he₀_eq,
        hv'_eq], by
          simp only [B_eff, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]
          omega,
        Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
          (Nat.add_le_add_left hW 1)) _) (by simpa only [B_eff, ↓reduceIte] using hmargin₀)⟩
    · refine ⟨e_sel lvl, by simp only [sels, bits', Function.update_of_ne hl, phase_lweEncrypt],
        by simpa only [B_eff, hl, ↓reduceIte] using hrest lvl hl,
        Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
          (Nat.add_le_add_left hW 1)) _)
          (by simpa only [B_eff, hl, ↓reduceIte] using hmargin_other lvl hl)⟩
  have hboot (lvl : Fin k) :=
    let ⟨v', hv_ph, hv_bd, hm'⟩ := hsel lvl
    isRGSW_circuitBootstrap b_br b_pf b_out ℓ_out B_S B_br B_pf (B_eff lvl) hq_odd hq_br hq_pf
      s_in S hS' cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1 hem0 heb0 hem1 heb1
      (sels lvl) (bits' lvl) v' hv_ph hv_bd hm'
  choose e₀' e₁' hrgsw he₀' he₁' using hboot
  exact toOuterMeasure_cmuxTree_leaf_bind_le b_out ℓ_out
    (circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) B_M B_leaf hq_out S bits' _
    e₀' e₁' hrgsw he₀' he₁' leafErrLaw leafMsgs idx outMsg hM_alt hbudget 0 {false}
    (by simpa only [ENNReal.coe_zero] using toOuterMeasure_not_le_zero_of_support hleaf_supp)
    (by simpa [bits'] using hne_alt)

/-! ### 5. Concrete Non-Vacuity and Boundary Witnesses -/

private def witCoinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witCoinLaw : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map witCoinVal

private noncomputable def witSparseBinLaw : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => ![b, !b]

private noncomputable def witPolyCoinLaw : PMF (Negacyclic ℤ 4) :=
  (PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witCoinVal (ω i)

private noncomputable def witBKLaw :
    PMF ((Fin 2 → Fin 27 → Negacyclic ℤ 4) × (Fin 2 → Fin 27 → Negacyclic ℤ 4)) :=
  bkErrLawOfCoeff witCoinVal fun (_ : Fin 2) (_ : RGSWCoeffIdx 4 27) =>
    PMF.uniformOfFintype Bool

private noncomputable def witPFKSLaw :
    PMF ((Fin 4 → Fin 27 → Negacyclic ℤ 4) × (Fin 27 → Negacyclic ℤ 4)) :=
  pfksErrLawOfCoeff witCoinVal fun _ : Fin 5 × Fin 27 × Fin 4 =>
    PMF.uniformOfFintype Bool

private noncomputable def witLeafErrLaw : PMF (Fin 4 → Negacyclic ℤ 4) :=
  (PMF.pi fun _ : Fin 4 × Fin 4 => PMF.uniformOfFintype Bool).map fun ω j =>
    Negacyclic.ofCoeffs fun i => witCoinVal (ω (j, i))

private def witLeafMsgs : Fin 4 → Negacyclic ℤ 4 :=
  ![Negacyclic.ofCoeffs ![0, 1, 2, 0], Negacyclic.ofCoeffs ![1, 2, 0, -1],
    Negacyclic.ofCoeffs ![2, 0, 1, 1], Negacyclic.ofCoeffs ![-1, 1, -1, 2]]

private theorem witAbs_coinVal_le (b : Bool) : |witCoinVal b| ≤ (1 : ℤ) := by
  cases b <;> decide

private theorem witWeight_le {s : Fin 2 → Bool} (hs : s ∈ witSparseBinLaw.support) :
    BitString.weight s ≤ 1 := by
  obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  cases b <;> decide

private theorem witCoin_supp {e : ℤ} (he : e ∈ witCoinLaw.support) : |e| ≤ (1 : ℤ) := by
  obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  exact witAbs_coinVal_le b

private theorem witPolyCoin_supp {S : Negacyclic ℤ 4} (hS : S ∈ witPolyCoinLaw.support) :
    ∀ r : Fin 4, |S.coeffs r| ≤ (1 : ℤ) := by
  obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hS
  intro r
  exact witAbs_coinVal_le (ω r)

private theorem witLeafErr_supp {e : Fin 4 → Negacyclic ℤ 4} (he : e ∈ witLeafErrLaw.support)
    (j : Fin 4) (r : Fin 4) : |(e j).coeffs r| ≤ (1 : ℤ) := by
  obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  exact witAbs_coinVal_le (ω (j, r))

private theorem witBKLaw_supp {err} (herr : err ∈ witBKLaw.support) :
    ∀ i j r, |(err.1 i j).coeffs r| ≤ (1 : ℕ) ∧ |(err.2 i j).coeffs r| ≤ (1 : ℕ) := by
  obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  intro i j r
  exact ⟨witAbs_coinVal_le _, witAbs_coinVal_le _⟩

private theorem witPFKSLaw_supp {err} (herr : err ∈ witPFKSLaw.support) :
    (∀ i j r, |(err.1 i j).coeffs r| ≤ (1 : ℕ)) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ (1 : ℕ) := by
  obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  exact ⟨fun i j r => witAbs_coinVal_le _, fun j r => witAbs_coinVal_le _⟩

private theorem witExpTail_lt_one :
    Real.toNNReal ((2 * 2 * 27 * 4 : ℝ) *
      (2 * Real.exp (-((81 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) +
    Real.toNNReal (((4 + 1) * 27 * 4 : ℝ) *
      (2 * Real.exp (-((81 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) +
    Real.toNNReal (((4 + 1) * 27 * 4 : ℝ) *
      (2 * Real.exp (-((81 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) < 1 := by
  have hexp : (3363 : ℝ) < Real.exp 3362 := by
    linarith [Real.add_one_lt_exp (x := 3362) (by norm_num)]
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  push_cast
  rw [show -(82 : ℝ) ^ 2 / (2 * 1 ^ 2) = -3362 by norm_num, Real.exp_neg, ← div_eq_mul_inv]
  have hpos := Real.exp_pos 3362
  field_simp
  nlinarith

-- Witness 1: `circuitBootRGSWErrorGame` `< 1` at `d = 4, n = 2, q = 2 ^ 27 - 1 = 134217727`,
-- `b = 1, ℓ = 27`, `B_out = 45927`, weight-1 sparse binary LWE secret (`W = 1 < n`), fair `±1`
-- coin RLWE secret, input error, and independent sub-Gaussian key errors (`σ = 1`, threshold `81`).
private example :
    (circuitBootRGSWErrorGame 134217727 1 1 1 27 45927 witSparseBinLaw witPolyCoinLaw witCoinLaw
      witBKLaw witPFKSLaw witPFKSLaw true).succProbability < 1 := by
  have h := succProbability_circuitBootRGSWErrorGame_le_of_subgaussian
    (n := 2) (d := 4) (q := 134217727) (ℓ_br := 27) (ℓ_pf := 27)
    1 1 1 27 45927 1 1 1 81 81 witSparseBinLaw witPolyCoinLaw witCoinLaw
    witCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
    witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    true (by decide) (by norm_num) (by norm_num) (by decide) (by decide) 0 0 0
    (toOuterMeasure_not_le_zero_of_support fun _ => witWeight_le)
    (toOuterMeasure_not_le_zero_of_support fun _ => witPolyCoin_supp)
    (toOuterMeasure_not_le_zero_of_support fun _ => witCoin_supp)
  simp only [zero_add] at h
  exact lt_of_le_of_lt h
    (by simpa only [Nat.cast_ofNat, NNReal.coe_one] using witExpTail_lt_one)

-- Witness 2: `circuitBootRGSWErrorGame` `= 1` half-modulus sharpness at the same parameters
-- (`d = 4, n = 2, q = 134217727, B_out = 45927`), with noisy `±1` coin secrets, noisy `±1` coin
-- keys, and noisy shifted input `witCoinLaw.map (· + q / 2)`: row `j₀ = 25` (`2 ^ 25 = 33554432`)
-- satisfies `45927 + 567 < 33554432`, forcing failure probability `1`.
private example :
    (circuitBootRGSWErrorGame 134217727 1 1 1 27 45927 witSparseBinLaw witPolyCoinLaw
      (witCoinLaw.map (· + ((134217727 / 2 : ℕ) : ℤ)))
      witBKLaw witPFKSLaw witPFKSLaw true).succProbability = 1 :=
  succProbability_circuitBootRGSWErrorGame_halfModulus_eq_one
    (n := 2) (d := 4) (q := 134217727) (ℓ_br := 27) (ℓ_pf := 27)
    1 1 1 27 45927 1 1 1 1 1 witSparseBinLaw witPolyCoinLaw witCoinLaw witBKLaw witPFKSLaw
    witPFKSLaw true (by decide) (by norm_num) (by norm_num)
    (fun _ h => witWeight_le h) (fun _ h => witPolyCoin_supp h) (fun _ h => witCoin_supp h)
    (fun _ h => witBKLaw_supp h) (fun _ h => witPFKSLaw_supp h) (fun _ h => witPFKSLaw_supp h)
    (by decide) ⟨⟨25, by decide⟩, by decide⟩

-- Witness 3: `circuitBootCMuxTreeDecodeErrorGame` `< 1` at `k = 2` (four distinct non-constant
-- leaves, `bits = ![true, false]` selecting leaf `1` with nonzero `outMsg = 2` at `idx = 1` in
-- `ZMod 3`, `q = 134217727` with `q % 3 = 1 ≠ 0`, noisy `±1` coin secrets, selector errors,
-- sub-Gaussian key errors, and noisy `±1` coin leaves).
private example :
    (circuitBootCMuxTreeDecodeErrorGame (p := 3) 134217727 1 1 1 27 witSparseBinLaw witPolyCoinLaw
      (fun _ => witCoinLaw) witBKLaw witPFKSLaw witPFKSLaw witLeafErrLaw witLeafMsgs
      ![true, false] 1 2).succProbability < 1 := by
  have h := succProbability_circuitBootCMuxTreeDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 4) (q := 134217727) (ℓ_br := 27) (ℓ_pf := 27) (k := 2) (p := 3)
    1 1 1 27 1 1 ![1, 1] 81 81 2 1 witSparseBinLaw witPolyCoinLaw (fun _ => witCoinLaw)
    witCoinVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
    witCoinVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    witLeafErrLaw witLeafMsgs ![true, false] 1 2 (by decide) (by norm_num) (by norm_num)
    (by norm_num) (fun lvl => by fin_cases lvl <;> decide) (by decide) (by decide) (by decide)
    0 0 ![0, 0] 0
    (toOuterMeasure_not_le_zero_of_support fun _ => witWeight_le)
    (toOuterMeasure_not_le_zero_of_support fun _ => witPolyCoin_supp)
    (fun lvl => by
      fin_cases lvl <;> exact toOuterMeasure_not_le_zero_of_support fun _ => witCoin_supp)
    (toOuterMeasure_not_le_zero_of_support fun _ h => witLeafErr_supp h _ 1)
  simp only [zero_add, add_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact lt_of_le_of_lt h
    (by simpa only [Nat.cast_ofNat, NNReal.coe_one] using witExpTail_lt_one)

-- Witness 4: `circuitBootCMuxTreeDecodeErrorGame` `= 1` single-selector half-modulus sharpness at
-- `k = 2`: selector `0` receives `witCoinLaw.map (· + q / 2)` while selector `1` receives
-- `witCoinLaw`, flipping `![true, false]` (leaf `1`, `coeff 1 = 2`) to `![false, false]` (leaf `0`,
-- `coeff 1 = 1 ≠ 2` in `ZMod 3`), forcing failure probability `1`.
private example :
    (circuitBootCMuxTreeDecodeErrorGame (p := 3) 134217727 1 1 1 27 witSparseBinLaw witPolyCoinLaw
      ![witCoinLaw.map (· + ((134217727 / 2 : ℕ) : ℤ)), witCoinLaw]
      witBKLaw witPFKSLaw witPFKSLaw witLeafErrLaw witLeafMsgs
      ![true, false] 1 2).succProbability = 1 :=
  succProbability_circuitBootCMuxTreeDecodeErrorGame_halfModulus_eq_one
    (n := 2) (d := 4) (q := 134217727) (ℓ_br := 27) (ℓ_pf := 27) (k := 2) (p := 3)
    1 1 1 27 1 1 ![1, 1] 1 1 2 1 witSparseBinLaw witPolyCoinLaw
    ![witCoinLaw.map (· + ((134217727 / 2 : ℕ) : ℤ)), witCoinLaw]
    witBKLaw witPFKSLaw witPFKSLaw witLeafErrLaw witLeafMsgs ![true, false] 1 2 0 witCoinLaw rfl
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (fun _ h => witWeight_le h) (fun _ h => witPolyCoin_supp h) (fun _ h => witCoin_supp h)
    (fun lvl hne _ h => by
      fin_cases lvl
      · exact (hne rfl).elim
      · exact witCoin_supp h)
    (fun _ h => witBKLaw_supp h) (fun _ h => witPFKSLaw_supp h) (fun _ h => witPFKSLaw_supp h)
    (fun _ h => witLeafErr_supp h _ 1) (by decide)
    (fun lvl hne => by
      fin_cases lvl
      · exact (hne rfl).elim
      · decide)
    (by decide) (by decide) (by decide)

end Cslib.Crypto.RLWE.TFHE
