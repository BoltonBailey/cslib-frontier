/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.CMuxTree
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Encoding
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith

/-!
# Probabilistic Decoding-Error Games for Depth-`k` RGSW CMux Trees

Extends the deterministic binary CMux tree of
`CslibFrontier/Crypto/Computational/RLWE/CMuxTree.lean` with probabilistic decoding-error games,
sub-Gaussian selector-error tail bounds, and exact `= 1` target-mismatch sharpness for oblivious
selection over `2 ^ k` BFV-encoded database leaves (background: [Brakerski2012],
[ChillottiGamaGeorgievaIzabachene2016], [FanVercauteren2012], [GentrySahaiWaters2013],
[Hoeffding1963], [Vershynin2018]):

1. **CMux-tree decoding-error game** (`cmuxTreeDecodeErrorGame`): samples an RLWE secret `s` from
   `sRLWELaw` and `k` RGSW bit-selector ciphertexts encrypting `bits : BitString k` via
   `TFHE.bkLaw` (i.e. `TFHE.rgswVecLaw` on `if bits i then 1 else 0`), evaluates
   `cmuxTree b ℓ k sel` over the `2 ^ k` noiseless trivial BFV leaves
   `BFV.trivialCt t (BFV.plainLift (db j))`, decrypts with `BFV.decrypt t s`, and outputs `true` iff
   the result differs from `expected`.
2. **General selector-tail bound** (`succProbability_cmuxTreeDecodeErrorGame_le`): under
   `q ≤ 2 ^ (ℓ * b)` and the BFV decryption margin
   `2 * (t * (k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)) + (q % t) * (t - 1)) < q`, failure to recover
   `db (BitString.equivFin k bits)` has probability at most `δ_sel`.
3. **Sub-Gaussian specialization** (`succProbability_cmuxTreeDecodeErrorGame_le_of_subgaussian`):
   bounds `δ_sel` by `2 * k * ℓ * d * (2 * exp (-(B_rgsw + 1)² / (2 * σ²)))` when the
   `2 * k * ℓ * d` selector error coefficients are drawn independently from sub-Gaussian laws via
   `CKKSAndTFHE.bkErrLawOfCoeff`.
4. **Target-mismatch sharpness** (`succProbability_cmuxTreeDecodeErrorGame_mismatch_eq_one`):
   when `expected ≠ db (BitString.equivFin k bits)` and `selErrLaw` has zero tail mass above
   `B_rgsw`, the game outputs `true` with exact probability `1`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/CMuxTree.lean` (deterministic algebraic
  phase selection and linear-in-`k` additive noise bound),
  `CslibFrontier/Crypto/Computational/RLWE/BFV/Basic.lean` (BFV trivial encoding and rounded
  decryption), and `CslibFrontier/Crypto/Computational/RLWE/TFHE/Noise.lean` (TFHE bootstrapping
  decoding-error games).
* Database leaves are noiseless trivial BFV encryptions `BFV.trivialCt t (BFV.plainLift (db j))`,
  matching server-side oblivious database selection with no noise or hypothesis on unselected
  leaves.
* Sub-Gaussian theorems take `σ : ℝ≥0` with no positivity side condition: at `σ = 0`, Lean's
  division-by-zero convention yields `Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a
  valid trivial upper bound matching `HasSubgaussianMGF`.
* Computational security (IND-CPA / RLWE hiding of the selector bits) and encrypted-leaf
  preprocessing are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.cmuxTreeDecodeErrorGame`: probabilistic decoding-error game for depth-`k`
  RGSW CMux-tree selection over `2 ^ k` trivial BFV-encoded leaves against target `expected`.

## Main results

* `Cslib.Crypto.RLWE.succProbability_cmuxTreeDecodeErrorGame_le`: general selector-tail bound on
  decoding failure.
* `Cslib.Crypto.RLWE.succProbability_cmuxTreeDecodeErrorGame_le_of_subgaussian`: exponential tail
  bound under independent sub-Gaussian selector error coefficients.
* `Cslib.Crypto.RLWE.succProbability_cmuxTreeDecodeErrorGame_mismatch_eq_one`: exact `= 1` failure
  probability under a mismatched target plaintext.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417, pp. 868--886,
  Springer, 2012.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  Lecture Notes in Computer Science, vol. 10031, pp. 3--33, Springer, 2016.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75--92, Springer, 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Crypto.RLWE.TFHE
open Probability ProbabilityTheory
open scoped NNReal

/-! ### 1. Decoding-Error Game -/

/-- Probabilistic decoding-error game for depth-`k` RGSW CMux-tree selection: samples an RLWE
secret `s` from `sRLWELaw` and `k` RGSW selector ciphertexts encrypting `bits : BitString k` via
`TFHE.bkLaw`, evaluates `cmuxTree b ℓ k sel` over the `2 ^ k` noiseless trivial BFV leaves
`BFV.trivialCt t (BFV.plainLift (db j))`, decrypts with `BFV.decrypt t s`, and outputs `true` iff
the result differs from `expected`. -/
@[expose] noncomputable def cmuxTreeDecodeErrorGame {d q t ℓ k : ℕ} [NeZero q] (b : ℕ)
    (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (selErrLaw : PMF ((Fin k → Fin ℓ → Negacyclic ℤ d) × (Fin k → Fin ℓ → Negacyclic ℤ d)))
    (bits : BitString k) (db : Fin (2 ^ k) → Negacyclic (ZMod t) d)
    (expected : Negacyclic (ZMod t) d) : Game := do
  let s ← sRLWELaw
  let sel ← bkLaw b s bits selErrLaw
  let leaves j : Ciphertext d q := BFV.trivialCt t (BFV.plainLift (db j))
  pure (decide (BFV.decrypt t s (cmuxTree b ℓ k sel leaves) ≠ expected))

/-! ### 2. Shared Private Tail Helper -/

private theorem toOuterMeasure_cmuxTreeGame_le {d q t ℓ k : ℕ} [NeZero t]
    (b B_rgsw : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (selErrLaw : PMF ((Fin k → Fin ℓ → Negacyclic ℤ d) × (Fin k → Fin ℓ → Negacyclic ℤ d)))
    (bits : BitString k) (db : Fin (2 ^ k) → Negacyclic (ZMod t) d)
    (expected : Negacyclic (ZMod t) d) (ev : Set Bool) (δ_sel : ℝ≥0)
    (hsel : selErrLaw.toOuterMeasure
      {err | ¬ ∀ lvl j i,
        |(err.1 lvl j).coeffs i| ≤ B_rgsw ∧ |(err.2 lvl j).coeffs i| ≤ B_rgsw} ≤ δ_sel)
    (hmargin :
      2 * (t * (k * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw)) + (q % t) * (t - 1)) < q)
    (hev : decide (db (BitString.equivFin k bits) ≠ expected) ∉ ev) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    (cmuxTreeDecodeErrorGame b sRLWELaw selErrLaw bits db expected).toOuterMeasure ev ≤
      (δ_sel : ENNReal) := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
  dsimp only
  rw [cmuxTreeDecodeErrorGame]
  refine PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun s => ?_
  have h := toOuterMeasure_rgswVec_bind_le b B_rgsw s
    (fun lvl => if bits lvl then 1 else 0) selErrLaw δ_sel 0 ev
    (fun sel => PMF.pure (decide (BFV.decrypt t s
      (cmuxTree b ℓ k sel fun j => BFV.trivialCt t (BFV.plainLift (db j))) ≠ expected)))
    hsel fun sel ⟨e₀, e₁, hrgsw, he₀, he₁⟩ => by
      obtain ⟨e_tree, hph, hbd⟩ := phase_cmuxTree_bits b ℓ B_rgsw hq s k bits sel e₀ e₁
        hrgsw he₀ he₁ fun j => BFV.trivialCt t (BFV.plainLift (db j))
      rw [BFV.phase_trivialCt, ← map_add] at hph
      have hdec := BFV.decrypt_correct_of_nat_bound s _ (db (BitString.equivFin k bits)) e_tree hph
        hbd hmargin
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by simpa only [hdec] using hev),
        ENNReal.coe_zero]
  simpa only [bkLaw, pmf_norm, add_zero] using h

/-! ### 3. General, Sub-Gaussian, and Sharpness Theorems -/

/-- Selector-tail bound for `cmuxTreeDecodeErrorGame`: under `q ≤ 2 ^ (ℓ * b)` and the BFV
decryption margin `2 * (t * (k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)) + (q % t) * (t - 1)) < q`,
the probability that `BFV.decrypt t s` disagrees with `db (BitString.equivFin k bits)` is at most
`δ_sel`. -/
theorem succProbability_cmuxTreeDecodeErrorGame_le {d q t ℓ k : ℕ} [NeZero t]
    (b B_rgsw : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (selErrLaw : PMF ((Fin k → Fin ℓ → Negacyclic ℤ d) × (Fin k → Fin ℓ → Negacyclic ℤ d)))
    (bits : BitString k) (db : Fin (2 ^ k) → Negacyclic (ZMod t) d)
    (hmargin :
      2 * (t * (k * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw)) + (q % t) * (t - 1)) < q)
    (δ_sel : ℝ≥0)
    (hsel : selErrLaw.toOuterMeasure
      {err | ¬ ∀ lvl j i,
        |(err.1 lvl j).coeffs i| ≤ B_rgsw ∧ |(err.2 lvl j).coeffs i| ≤ B_rgsw} ≤ δ_sel) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    (cmuxTreeDecodeErrorGame b sRLWELaw selErrLaw bits db
        (db (BitString.equivFin k bits))).succProbability ≤ δ_sel :=
  Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_cmuxTreeGame_le b B_rgsw hq sRLWELaw selErrLaw bits db _ {true} δ_sel hsel
      hmargin (by simp))

/-- Sub-Gaussian tail specialization for `cmuxTreeDecodeErrorGame`: when the `2 * k * ℓ * d`
selector error coefficients are sampled independently from finite sub-Gaussian laws with variance
proxy `σ ^ 2` via `CKKSAndTFHE.bkErrLawOfCoeff`, failure probability is at most
`2 * k * ℓ * d * (2 * exp (-(B_rgsw + 1)² / (2 * σ²)))`. -/
theorem succProbability_cmuxTreeDecodeErrorGame_le_of_subgaussian
    {d q t ℓ k : ℕ} [NeZero t] {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (b B_rgsw : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (val : Ω → ℤ) (μ : Fin k → CKKSAndTFHE.RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ≥0)
    (hsub : ∀ lvl idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ lvl idx).toMeasure)
    (bits : BitString k) (db : Fin (2 ^ k) → Negacyclic (ZMod t) d)
    (hmargin :
      2 * (t * (k * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw)) + (q % t) * (t - 1)) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    (cmuxTreeDecodeErrorGame b sRLWELaw (bkErrLawOfCoeff val μ) bits db
        (db (BitString.equivFin k bits))).succProbability ≤
      Real.toNNReal ((2 * k * ℓ * d : ℝ) *
        (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) :=
  succProbability_cmuxTreeDecodeErrorGame_le b B_rgsw hq sRLWELaw _ bits db hmargin _
    (bkErrLawOfCoeff_tail_subgaussian_le val μ σ B_rgsw hsub)

/-- Exact `= 1` target-mismatch sharpness for `cmuxTreeDecodeErrorGame`: when `expected` differs
from `db (BitString.equivFin k bits)` and `selErrLaw` is supported within `B_rgsw`, every supported
execution recovers `db (BitString.equivFin k bits) ≠ expected` and the game reports failure with
probability `1`. -/
theorem succProbability_cmuxTreeDecodeErrorGame_mismatch_eq_one {d q t ℓ k : ℕ}
    [NeZero t] (b B_rgsw : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (selErrLaw : PMF ((Fin k → Fin ℓ → Negacyclic ℤ d) × (Fin k → Fin ℓ → Negacyclic ℤ d)))
    (bits : BitString k) (db : Fin (2 ^ k) → Negacyclic (ZMod t) d)
    (expected : Negacyclic (ZMod t) d)
    (hne : expected ≠ db (BitString.equivFin k bits))
    (hmargin :
      2 * (t * (k * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw)) + (q % t) * (t - 1)) < q)
    (hsel : selErrLaw.toOuterMeasure
      {err | ¬ ∀ lvl j i,
        |(err.1 lvl j).coeffs i| ≤ B_rgsw ∧ |(err.2 lvl j).coeffs i| ≤ B_rgsw} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hmargin).ne'⟩
    (cmuxTreeDecodeErrorGame b sRLWELaw selErrLaw bits db expected).succProbability = 1 :=
  Game.succProbability_eq_one_of_toOuterMeasure_false_zero <| by
    simpa only [ENNReal.coe_zero] using
      toOuterMeasure_cmuxTreeGame_le b B_rgsw hq sRLWELaw selErrLaw bits db expected {false} 0 hsel
        hmargin (by simp [hne.symm])

/-! ### 4. Concrete Non-Degenerate Witnesses -/

private def witCoinVal (x : Bool) : ℤ := if x then 1 else -1

private def witBits : BitString 2 := ![true, false]

private def witDB : Fin 4 → Negacyclic (ZMod 4) 2 :=
  ![Negacyclic.ofCoeffs ![0, 1],
    Negacyclic.ofCoeffs ![2, 3],
    Negacyclic.ofCoeffs ![1, 2],
    Negacyclic.ofCoeffs ![3, 0]]

private theorem wit_selected_idx : BitString.equivFin 2 witBits = 1 :=
  Fin.ext (by simpa [witBits, Fin.sum_univ_two] using BitString.val_equivFin_eq_sum witBits)

private theorem wit_selected_ne_zero : witDB (BitString.equivFin 2 witBits) ≠ 0 := by
  rw [wit_selected_idx]
  intro h0
  have h2 : (2 : ZMod 4) = 0 := by
    simpa only [witDB, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
      Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_zero, Pi.zero_apply] using
      congrArg (fun p => p.coeffs 0) h0
  exact absurd h2 (by decide)

private theorem wit_coin_sel_tail_zero :
    (bkErrLawOfCoeff witCoinVal
      (fun (_ : Fin 2) (_ : CKKSAndTFHE.RGSWCoeffIdx 2 13) =>
        PMF.uniformOfFintype Bool)).toOuterMeasure
      {err | ¬ ∀ lvl j i,
        |(err.1 lvl j).coeffs i| ≤ (3 : ℤ) ∧ |(err.2 lvl j).coeffs i| ≤ (3 : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun err herr hbad => ?_]
  rw [bkErrLawOfCoeff, PMF.mem_support_map_iff] at herr
  obtain ⟨ω, _, rfl⟩ := herr
  refine hbad fun lvl j i => ⟨?_, ?_⟩
  · rw [coeffs_rgswErrPoly₀]
    cases ω lvl ⟨false, j, i⟩
    · simp [witCoinVal]
    · simp [witCoinVal]
  · rw [coeffs_rgswErrPoly₁]
    cases ω lvl ⟨true, j, i⟩
    · simp [witCoinVal]
    · simp [witCoinVal]

/-- Non-degenerate strictly `< 1` sub-Gaussian witness for a depth-2 (4-leaf) CMux tree at
`d = 2, t = 4, b = 1, ℓ = 13, q = 8191, B_rgsw = 3, σ = 1` (nonzero wrap-around `q % t = 3`,
uniform RLWE secret, fair `±1` coin RGSW selector errors, selector bits `![true, false]` picking
the nonzero non-constant leaf `db 1 = 2 + 3X`, and tail `208 * exp (-8) < 1`). -/
private example :
    let sLaw := PMF.uniformOfFintype (Negacyclic (ZMod 8191) 2)
    let selLaw := bkErrLawOfCoeff witCoinVal
      (fun (_ : Fin 2) (_ : CKKSAndTFHE.RGSWCoeffIdx 2 13) => PMF.uniformOfFintype Bool)
    witDB (BitString.equivFin 2 witBits) ≠ 0 ∧
      (cmuxTreeDecodeErrorGame 1 sLaw selLaw witBits witDB
        (witDB (BitString.equivFin 2 witBits))).succProbability < 1 := by
  have hle := succProbability_cmuxTreeDecodeErrorGame_le_of_subgaussian
    (d := 2) (q := 8191) (t := 4) (ℓ := 13) (k := 2) 1 3 (by decide)
    (PMF.uniformOfFintype (Negacyclic (ZMod 8191) 2)) witCoinVal
    (fun _ _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) witBits witDB (by decide)
  have htail_lt :
      Real.toNNReal ((2 * (2 : ℕ) * (13 : ℕ) * (2 : ℕ) : ℝ) *
        (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) < 1 := by
    have harg : -((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -8 := by norm_num
    rw [harg, ← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
    have hexp : (256 : ℝ) ≤ Real.exp 8 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
      rw [← Real.exp_natCast_mul] at hpow
      norm_num at hpow
      linarith
    have hinv : Real.exp (-8 : ℝ) ≤ 1 / 256 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp
    push_cast
    linarith
  exact ⟨wit_selected_ne_zero, lt_of_le_of_lt hle htail_lt⟩

/-- Non-degenerate exact `= 1` target-mismatch witness on the same depth-2 (4-leaf) CMux tree with
uniform RLWE secret, fair `±1` coin RGSW selector errors, and wrong target `0 ≠ db 1`. -/
private example :
    let sLaw := PMF.uniformOfFintype (Negacyclic (ZMod 8191) 2)
    let selLaw := bkErrLawOfCoeff witCoinVal
      (fun (_ : Fin 2) (_ : CKKSAndTFHE.RGSWCoeffIdx 2 13) => PMF.uniformOfFintype Bool)
    (cmuxTreeDecodeErrorGame 1 sLaw selLaw witBits witDB 0).succProbability = 1 := by
  exact succProbability_cmuxTreeDecodeErrorGame_mismatch_eq_one (ℓ := 13) 1 3 (by decide) _ _
    witBits witDB 0 wit_selected_ne_zero.symm (by decide) wit_coin_sel_tail_zero

/-- Non-degenerate genuine noise-overflow failure witness evaluated at the true selected leaf
`db (BitString.equivFin 1 ![true]) = 1 ≠ 0` for `d = 2, t = 4, b = 1, ℓ = 13, q = 8191, k = 1`:
under uniform RLWE secret and deterministic RGSW selector body-error `2047` on digit `0`
(violating the decryption margin `q / (2 * t) = 1023`), every execution adds phase error `2047` to
`Δ = 2047`, shifting the decoded constant term from `1` to `ZMod.modulusSwitch 4 4094 = 2 ≠ 1` and
yielding exact decoding-failure probability `1`. -/
private example :
    let sLaw := PMF.uniformOfFintype (Negacyclic (ZMod 8191) 2)
    let bits : BitString 1 := ![true]
    let db : Fin 2 → Negacyclic (ZMod 4) 2 := ![0, Negacyclic.ofCoeffs ![1, 0]]
    let e₁ : Fin 1 → Fin 13 → Negacyclic ℤ 2 :=
      fun _ j => if j = 0 then Negacyclic.ofCoeffs ![2047, 0] else 0
    (cmuxTreeDecodeErrorGame 1 sLaw (PMF.pure (0, e₁)) bits db
      (db (BitString.equivFin 1 bits))).succProbability = 1 := by
  intro sLaw bits db e₁
  have hidx : BitString.equivFin 1 bits = 1 :=
    Fin.ext (by simpa [bits] using BitString.val_equivFin_eq_sum bits)
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  rw [cmuxTreeDecodeErrorGame, ← ENNReal.coe_zero]
  simp only [bkLaw, rgswVecLaw, pmf_norm, PMF.pure_bind]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun s =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a₀ =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a₁ => ?_
  let sel : Fin 1 → RGSWCiphertext 2 8191 13 :=
    fun i => rgswEncrypt 1 s (if bits i then 1 else 0) (a₀ i) (a₁ i) 0 (e₁ i)
  let leaves : Fin 2 → Ciphertext 2 8191 := fun j => BFV.trivialCt 4 (BFV.plainLift (db j))
  let m' : Negacyclic (ZMod 4) 2 := Negacyclic.ofCoeffs ![2, 0]
  have hph : (cmuxTree 1 13 1 sel leaves).phase s =
      castPoly ((BFV.delta 8191 4 : ℤ) • BFV.plainLift m' + 0) := by
    have hcm := phase_rgswCMux 1 13 (by decide) s 1 (sel 0) 0 (e₁ 0)
      (isRGSW_rgswEncrypt 1 s 1 (a₀ 0) (a₁ 0) 0 (e₁ 0)) (leaves 0) (leaves 1)
    have h0 : polyDecomp 1 13 (leaves 1 - leaves 0).body 0 = 1 := by
      ext i
      fin_cases i
      · decide
      · decide
    have hext :
        rgswExtNoise 1 13 (leaves 1 - leaves 0) 0 (e₁ 0) = Negacyclic.ofCoeffs ![2047, 0] := by
      simp only [rgswExtNoise, dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add, e₁, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h0, one_mul]
    change (rgswCMux 1 13 (sel 0) (leaves 0) (leaves 1)).phase s = _
    rw [hcm, hext, BFV.phase_trivialCt, BFV.phase_trivialCt, sub_self, zero_mul, zero_add, one_mul,
      ← map_add, add_zero]
    congr 1
    ext i
    fin_cases i
    · decide
    · decide
  have hdec := BFV.decrypt_correct_of_nat_bound (B := 0) s _ m' 0 hph (by simp) (by decide)
  have hne : BFV.decrypt 4 s (cmuxTree 1 13 1 sel leaves) ≠ db (BitString.equivFin 1 bits) := by
    rw [hdec, hidx]
    intro heq
    have h2 : (2 : ZMod 4) = 1 := by
      simpa [m', db] using congrArg (fun p => p.coeffs 0) heq
    exact absurd h2 (by decide)
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by simpa using hne), ENNReal.coe_zero]

end Cslib.Crypto.RLWE
