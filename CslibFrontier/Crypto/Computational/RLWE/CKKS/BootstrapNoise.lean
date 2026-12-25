/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Bootstrap
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Game and Sub-Gaussian Tails for CKKS Bootstrapping

Probabilistic decoding-error game, generic union bound, exact `= 1` mismatch theorem, and
sub-Gaussian `ℓ_∞` tail specialization for the four-stage CKKS bootstrapping pipeline
`ckksBootstrap` of `CslibFrontier.Crypto.Computational.RLWE.CKKS.Bootstrap` (background:
[CheonHanKimKimSong2018], [CheonKimKimSong2017], [Vershynin2018], [Hoeffding1963]):

1. **Key sampling and error game** (`bootstrapKeysLaw`, `ckksBootstrapErrorGame`): samples the
   active relinearization keys (`0 ≤ k ≤ L_top`), the `CoeffToSlot` rotation and conjugation keys
   at `L_top`, and the `SlotToCoeff` rotation keys at `ℓ_out` via `PMF.pi` and `kskLaw` with
   uniform masks, then runs `ckksBootstrap` on a freshly masked ciphertext `ct_in` with sampled
   integer phase `v_in` and checks whether any slot error exceeds `ε_target`.
2. **Trivial-slot, union-bound, and mismatch theorems**
   (`succProbability_ckksBootstrapErrorGame_zero`, `succProbability_ckksBootstrapErrorGame_le`,
   `succProbability_ckksBootstrapErrorGame_eq_one`): proves failure probability `0` when `m = 0`,
   bounds failure probability by the sum of the secret, input-phase, and per-key error tail bounds
   whenever the worst-case deterministic bound of `decrypt_ckksBootstrap_error_le` fits within
   `ε_target`, and proves exact probability `1` when a target slot deviates beyond the error
   envelope on the laws' supports.
3. **Sub-Gaussian key errors** (`succProbability_ckksBootstrapErrorGame_le_of_subgaussian`):
   specializes the union bound to independent sub-Gaussian coefficient laws via
   `Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian`, giving an explicit exponential tail
   in the total number of key error coefficients across all four key families.

## Scope

* **Deterministic extension above `L_top`:** `BootstrapKeys.rlk` is indexed by `k : ℕ`, whereas
  `ckksBootstrap` accesses only levels `k ≤ L_top = ℓ_out + r + b + s + 1`. To avoid an infinite
  product distribution, `bootstrapKeysLaw` samples the finite active slice `k : Fin (L_top + 1)`
  via `Probability.PMF.pi` and `kskLaw`, and extends unused levels `k > L_top` deterministically
  with noiseless `kskEncrypt P.b (castPoly s_key) (castPoly s_key ^ 2) 0 0` so `P.ValidRelinKeys`
  holds across all `k : ℕ`.
* **Worst-case error propagation with probabilistic tails:** every key error is controlled
  entrywise in `ℓ_∞` and fed into the deterministic `decrypt_ckksBootstrap_error_le` envelope,
  requiring no independence assumption across reused keys in `CoeffToSlot`, `EvalMod`, and
  `SlotToCoeff`. Variance-based central-limit analysis of multi-stage noise propagation and
  computational security assumptions are out of scope.
* **Zero-proxy convention:** sub-Gaussian tail bounds require no positivity hypothesis on the
  variance proxies `σ`; at `σ = 0`, Lean's division yields `-t ^ 2 / 0 = 0`, giving the trivial
  bound `2 * exp 0 = 2`.
* **Relation to sibling CKKS modules:**
  - `CslibFrontier.Crypto.Computational.RLWE.CKKS.Bootstrap` proves the deterministic worst-case
    bounds `ckksBootstrap_phase_and_error_le` and `decrypt_ckksBootstrap_error_le` consumed here.
  - `CslibFrontier.Crypto.Computational.RLWE.CKKS.ModRaise` and
    `CslibFrontier.Crypto.Computational.RLWE.CKKS.Chebyshev` formalize the deterministic linear
    and polynomial evaluation stages without sampling laws or failure games.
  - `CslibFrontier.Crypto.Computational.RLWE.CKKS.LeveledINDCPAD` formalizes IND-CPA^D security
    for noise-flooded leveled CKKS circuits without bootstrapping.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.bootstrapKeysLaw`: sampling distribution of `BootstrapKeys` via `PMF.pi`
  and `kskLaw` on the active levels, with deterministic noiseless extension for `k > L_top`.
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrapErrorGame`: probabilistic decoding-error game for
  `ckksBootstrap` checking whether any slot exceeds `ε_target`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksBootstrapErrorGame_zero`: exact `0` failure
  probability at `m = 0` (`0` complex slots).
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksBootstrapErrorGame_le`: generic union bound on
  `ckksBootstrapErrorGame` from secret, input-phase, and key-error tail bounds.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksBootstrapErrorGame_eq_one`: exact `= 1` failure
  probability under support bounds and a target-slot mismatch exceeding the error budget.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksBootstrapErrorGame_le_of_subgaussian`: exponential
  `ℓ_∞` tail bound under independent sub-Gaussian key-error coefficients.

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360–384, Springer International
  Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open Cslib.ForMathlib.Polynomial.Chebyshev MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Key Sampling and Decoding-Error Game -/

/-- Sampling distribution of `BootstrapKeys P L_top ℓ_out ksC2s ksS2c` under integer secret
`s_key`: samples the active relinearization keys (`k : Fin (L_top + 1)`), `CoeffToSlot` rotation
and conjugation keys at `L_top`, and `SlotToCoeff` rotation keys at `ℓ_out` independently via
`Probability.PMF.pi` and `kskLaw` with uniform masks and integer errors reduced modulo each level
modulus. Unused relinearization levels `k > L_top` are filled deterministically with noiseless
`kskEncrypt`. -/
@[expose] noncomputable def bootstrapKeysLaw {m : ℕ} (P : LeveledParams m) (L_top ℓ_out : ℕ)
    (ksC2s ksS2c : KeySwitchSpec) (s_key : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : Fin (L_top + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (BootstrapKeys P L_top ℓ_out ksC2s ksS2c) :=
  letI : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  let sTop : Negacyclic (ZMod (P.q L_top)) (2 ^ m) := castPoly s_key
  let sOut : Negacyclic (ZMod (P.q ℓ_out)) (2 ^ m) := castPoly s_key
  do
    let rlkFin ← Probability.PMF.pi fun k : Fin (L_top + 1) =>
      let sk : Negacyclic (ZMod (P.q k.val)) (2 ^ m) := castPoly s_key
      kskLaw (P.ksLen k.val) P.b ((rlkErrLaw k).map (castPoly (q := P.q k.val))) sk (sk ^ 2)
    let rotC2s ← Probability.PMF.pi fun j : Fin (2 ^ m / 2) =>
      kskLaw ksC2s.ℓ ksC2s.b ((rotC2sErrLaw j).map (castPoly (q := P.q L_top))) sTop
        (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) sTop)
    let ckC2s ← kskLaw ksC2s.ℓ ksC2s.b (ckC2sErrLaw.map (castPoly (q := P.q L_top))) sTop
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_sub_one (pow_ne_zero m two_ne_zero)) sTop)
    let rotS2c ← Probability.PMF.pi fun j : Fin (2 ^ m / 2) =>
      kskLaw ksS2c.ℓ ksS2c.b ((rotS2cErrLaw j).map (castPoly (q := P.q ℓ_out))) sOut
        (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) sOut)
    let rlk (k : ℕ) : KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k) :=
      if hk : k ≤ L_top then rlkFin ⟨k, Nat.lt_succ_of_le hk⟩
      else kskEncrypt P.b (castPoly (q := P.q k) s_key) ((castPoly (q := P.q k) s_key) ^ 2) 0 0
    pure ⟨rlk, rotC2s, ckC2s, rotS2c⟩

open Classical in
/-- Probabilistic decoding-error game for four-stage CKKS bootstrapping: samples integer secret
`s_key`, evaluation keys `keys` from `bootstrapKeysLaw`, a uniform input mask `a` modulo `q₀`,
and an integer input phase `v_in` from `inPhaseLaw`; forms
`ct_in := ⟨a, a * castPoly s_key + castPoly v_in⟩`; runs `ckksBootstrap`; and returns `true` iff
some slot `j : Fin (2 ^ m / 2)` has decryption error strictly above `ε_target` relative to `z j`
at scale `Δ_dec`. -/
@[expose] noncomputable def ckksBootstrapErrorGame {m : ℕ} (P : LeveledParams m)
    (b s r ℓ_out q₀ : ℕ) [NeZero q₀] (ksC2s ksS2c : KeySwitchSpec)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (Δ_dec : ℝ) (z : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game := do
  let s_key ← secretLaw
  let keys ← bootstrapKeysLaw P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c s_key
    rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q₀) (2 ^ m))
  let v_in ← inPhaseLaw
  let ct_in : Ciphertext (2 ^ m) q₀ :=
    ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩
  let ct_out := ckksBootstrap P keys diags c ct_in
  pure (decide (∃ j : Fin (2 ^ m / 2),
    ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_dec
      (castPoly (q := P.q ℓ_out) s_key) ct_out j - z j‖))

/-! ### Trivial-Slot Theorem and Shared Key-Law Tail Helpers -/

/-- At `m = 0`, `Fin (2 ^ 0 / 2)` is empty, so `ckksBootstrapErrorGame` has failure probability
exactly `0`. -/
theorem succProbability_ckksBootstrapErrorGame_zero (P : LeveledParams 0)
    (b s r ℓ_out q₀ : ℕ) [NeZero q₀] (ksC2s ksS2c : KeySwitchSpec)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkErrLaw : Fin (ℓ_out + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rotC2sErrLaw : Fin (2 ^ 0 / 2) → PMF (Negacyclic ℤ (2 ^ 0)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rotS2cErrLaw : Fin (2 ^ 0 / 2) → PMF (Negacyclic ℤ (2 ^ 0)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (diags : BootstrapDiags 0) (c : Fin (2 ^ (b + s)) → ℝ)
    (Δ_dec : ℝ) (z : Fin (2 ^ 0 / 2) → ℂ) (ε_target : ℝ) :
    (ckksBootstrapErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c Δ_dec z ε_target).succProbability = 0 := by
  have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
    fun _ ⟨j, _⟩ => Fin.elim0 j
  simp only [ckksBootstrapErrorGame, Game.succProbability, hfalse, decide_false, pmf_norm,
    PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

private theorem toOuterMeasure_kskLaw_bad_le {d q ℓ b B : ℕ} [NeZero q]
    (errIntLaw : PMF (Negacyclic ℤ d)) (s s_in : Negacyclic (ZMod q) d)
    {δ : ℝ≥0} (herr : errIntLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤ δ) :
    (kskLaw ℓ b (errIntLaw.map (castPoly (q := q))) s s_in).toOuterMeasure
      {ksk | ¬ ∃ e : Fin ℓ → Negacyclic ℤ d,
        IsKSK b s s_in ksk e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)} ≤
      (((ℓ : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) := by
  let bad (j : Fin ℓ) : Set (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) :=
    {p | ¬ ∃ e : Negacyclic ℤ d,
      (⟨p.1, p.2⟩ : Ciphertext d q).phase s = (2 ^ (j.val * b) : ZMod q) • s_in + castPoly e ∧
      ∀ i, |e.coeffs i| ≤ (B : ℤ)}
  have hsub : (fun f : Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d =>
        (⟨fun j => ⟨(f j).1, (f j).2⟩⟩ : KeySwitchKey d q ℓ)) ⁻¹'
      {ksk | ¬ ∃ e : Fin ℓ → Negacyclic ℤ d,
        IsKSK b s s_in ksk e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)} ⊆
      {f | ∃ j, f j ∈ bad j} := fun f hf => by
    by_contra hnot
    have hcoord (j : Fin ℓ) : ∃ e : Negacyclic ℤ d,
        (⟨(f j).1, (f j).2⟩ : Ciphertext d q).phase s =
          (2 ^ (j.val * b) : ZMod q) • s_in + castPoly e ∧
        ∀ i, |e.coeffs i| ≤ (B : ℤ) := not_not.mp fun hj => hnot ⟨j, hj⟩
    choose e he_ph he_bd using hcoord
    exact hf ⟨e, he_ph, he_bd⟩
  rw [kskLaw, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((Probability.PMF.toOuterMeasure_pi_exists_le _ bad).trans ?_)
  have hcoord (j : Fin ℓ) :
      (do
        let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
        let e ← errIntLaw.map (castPoly (q := q))
        return (a, a * s + (2 ^ (j.val * b) : ZMod q) • s_in + e)).toOuterMeasure (bad j) ≤
        (δ : ℝ≥0∞) := by
    simp only [pmf_norm, PMF.bind_map]
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (Probability.PMF.toOuterMeasure_bind_le_add errIntLaw _
        {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} (bad j) 0 fun e _ he => ?_).trans
        (by simpa only [add_zero] using herr)
    have hmem : (a, a * s + (2 ^ (j.val * b) : ZMod q) • s_in + castPoly e) ∉ bad j :=
      not_not.mpr ⟨e, by
        simp only [Ciphertext.phase]
        ring, not_not.mp he⟩
    simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right hmem, le_rfl]
  calc ∑ j : Fin ℓ, _ ≤ ∑ _j : Fin ℓ, (δ : ℝ≥0∞) := Finset.sum_le_sum fun j _ => hcoord j
    _ = (((ℓ : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) := by simp

private theorem toOuterMeasure_kskLaw_bind_le {d q ℓ b B : ℕ} [NeZero q]
    (errIntLaw : PMF (Negacyclic ℤ d)) (s s_in : Negacyclic (ZMod q) d)
    {δ : ℝ≥0} (herr : errIntLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤ δ)
    (ev : Set Bool) (cont : KeySwitchKey d q ℓ → PMF Bool) {errRest : ℝ≥0∞}
    (hgood : ∀ ksk, (∃ e : Fin ℓ → Negacyclic ℤ d,
      IsKSK b s s_in ksk e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)) →
      (cont ksk).toOuterMeasure ev ≤ errRest) :
    ((kskLaw ℓ b (errIntLaw.map (castPoly (q := q))) s s_in).bind cont).toOuterMeasure ev ≤
      (((ℓ : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) + errRest :=
  (Probability.PMF.toOuterMeasure_bind_le_add _ _ _ ev errRest fun ksk _ hk =>
    hgood ksk (not_not.mp hk)).trans
    (add_le_add (toOuterMeasure_kskLaw_bad_le errIntLaw s s_in herr) le_rfl)

private theorem toOuterMeasure_pi_kskLaw_bind_le {ι : Type*} [Fintype ι] {d : ℕ}
    {q ℓ : ι → ℕ} [∀ k, NeZero (q k)] (b B : ℕ)
    (errIntLaw : ι → PMF (Negacyclic ℤ d)) (s s_in : ∀ k, Negacyclic (ZMod (q k)) d)
    (δ : ι → ℝ≥0)
    (herr : ∀ k, (errIntLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤ δ k)
    (ev : Set Bool) (cont : (∀ k, KeySwitchKey d (q k) (ℓ k)) → PMF Bool) {errRest : ℝ≥0∞}
    (hgood : ∀ ks, (∀ k, ∃ e : Fin (ℓ k) → Negacyclic ℤ d,
      IsKSK b (s k) (s_in k) (ks k) e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)) →
      (cont ks).toOuterMeasure ev ≤ errRest) :
    ((Probability.PMF.pi fun k =>
      kskLaw (ℓ k) b ((errIntLaw k).map (castPoly (q := q k))) (s k) (s_in k)).bind
        cont).toOuterMeasure ev ≤
      ((∑ k : ι, (ℓ k : ℝ≥0) * δ k : ℝ≥0) : ℝ≥0∞) + errRest := by
  refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
    {ks | ¬ ∀ k, ∃ e : Fin (ℓ k) → Negacyclic ℤ d,
      IsKSK b (s k) (s_in k) (ks k) e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)} ev errRest
    fun ks _ hks => hgood ks (not_not.mp hks)).trans (add_le_add ?_ le_rfl)
  let bad (k : ι) : Set (KeySwitchKey d (q k) (ℓ k)) :=
    {ksk | ¬ ∃ e : Fin (ℓ k) → Negacyclic ℤ d,
      IsKSK b (s k) (s_in k) ksk e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)}
  have hsub : {ks : ∀ k, KeySwitchKey d (q k) (ℓ k) | ¬ ∀ k, ∃ e : Fin (ℓ k) → Negacyclic ℤ d,
      IsKSK b (s k) (s_in k) (ks k) e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ)} ⊆
    {ks | ∃ k, ks k ∈ bad k} := fun _ h => not_forall.mp h
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((Probability.PMF.toOuterMeasure_pi_exists_le _ bad).trans ?_)
  push_cast
  exact Finset.sum_le_sum fun k _ => toOuterMeasure_kskLaw_bad_le (errIntLaw k) (s k) (s_in k)
    (herr k)

private theorem toOuterMeasure_bootstrapGame_bind_le {m L_top ℓ_out q₀ : ℕ} [NeZero q₀]
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : P.q L_top ≤ 2 ^ (ksC2s.ℓ * ksC2s.b)) (hq_s2c : P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (L_top + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (badIn : Set (Negacyclic ℤ (2 ^ m))) (ev : Set Bool)
    (cont : Negacyclic ℤ (2 ^ m) → BootstrapKeys P L_top ℓ_out ksC2s ksS2c →
      Negacyclic (ZMod q₀) (2 ^ m) → Negacyclic ℤ (2 ^ m) → PMF Bool)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (L_top + 1) → ℝ≥0) (δ_rotC2s : Fin (2 ^ m / 2) → ℝ≥0)
    (δ_ck : ℝ≥0) (δ_rotS2c : Fin (2 ^ m / 2) → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : inPhaseLaw.toOuterMeasure badIn ≤ δ_in)
    (hrlk : ∀ k, (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk k)
    (hrotC2s : ∀ j, (rotC2sErrLaw j).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksC2s.noiseBound : ℤ)} ≤ δ_rotC2s j)
    (hck : ckC2sErrLaw.toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksC2s.noiseBound : ℤ)} ≤ δ_ck)
    (hrotS2c : ∀ j, (rotS2cErrLaw j).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksS2c.noiseBound : ℤ)} ≤ δ_rotS2c j)
    (hgood : ∀ s_key keys a v_in, ValidBootstrapKeys s_key keys → v_in ∉ badIn →
      (cont s_key keys a v_in).toOuterMeasure ev ≤ 0) :
    ((do
      let s_key ← secretLaw
      let keys ← bootstrapKeysLaw P L_top ℓ_out ksC2s ksS2c s_key
        rlkErrLaw rotC2sErrLaw ckC2sErrLaw rotS2cErrLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q₀) (2 ^ m))
      let v_in ← inPhaseLaw
      cont s_key keys a v_in).toOuterMeasure ev).toNNReal ≤
      δ_s + δ_in +
        (∑ k : Fin (L_top + 1), (P.ksLen k.val : ℝ≥0) * δ_rlk k) +
        (∑ j : Fin (2 ^ m / 2), (ksC2s.ℓ : ℝ≥0) * δ_rotC2s j) +
        (ksC2s.ℓ : ℝ≥0) * δ_ck +
        (∑ j : Fin (2 ^ m / 2), (ksS2c.ℓ : ℝ≥0) * δ_rotS2c j) := by
  let _ : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq rfl
  simp only [bootstrapKeysLaw, pmf_norm, ENNReal.coe_add]
  set S_rlk : ℝ≥0∞ := ((∑ k : Fin (L_top + 1), (P.ksLen k.val : ℝ≥0) * δ_rlk k : ℝ≥0) : ℝ≥0∞)
  set S_rotC2s : ℝ≥0∞ := ((∑ j : Fin (2 ^ m / 2), (ksC2s.ℓ : ℝ≥0) * δ_rotC2s j : ℝ≥0) : ℝ≥0∞)
  set S_ck : ℝ≥0∞ := (((ksC2s.ℓ : ℝ≥0) * δ_ck : ℝ≥0) : ℝ≥0∞)
  set S_rotS2c : ℝ≥0∞ := ((∑ j : Fin (2 ^ m / 2), (ksS2c.ℓ : ℝ≥0) * δ_rotS2c j : ℝ≥0) : ℝ≥0∞)
  refine (Probability.PMF.toOuterMeasure_bind_le_add secretLaw _ _ ev
    (S_rlk + (S_rotC2s + (S_ck + (S_rotS2c + (δ_in : ℝ≥0∞))))) fun s_key _ hs_ok => ?_).trans
    ((add_le_add hs le_rfl).trans_eq (by ac_rfl))
  refine toOuterMeasure_pi_kskLaw_bind_le P.b P.kskBound rlkErrLaw _ _ δ_rlk hrlk ev _
    fun rlkFin hrlk_ok => ?_
  refine toOuterMeasure_pi_kskLaw_bind_le ksC2s.b ksC2s.noiseBound rotC2sErrLaw _ _ δ_rotC2s
    hrotC2s ev _ fun rotC2s hrotC2s_ok => ?_
  refine toOuterMeasure_kskLaw_bind_le ckC2sErrLaw _ _ hck ev _
    fun ckC2s hck_ok => ?_
  refine toOuterMeasure_pi_kskLaw_bind_le ksS2c.b ksS2c.noiseBound rotS2cErrLaw _ _ δ_rotS2c
    hrotS2c ev _ fun rotS2c hrotS2c_ok => ?_
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    (Probability.PMF.toOuterMeasure_bind_le_add inPhaseLaw _ badIn ev 0
      fun v_in _ hv_ok => ?_).trans (by simpa only [add_zero] using hin)
  have hkeys : ValidBootstrapKeys s_key ⟨fun k => if hk : k ≤ L_top then
        rlkFin ⟨k, Nat.lt_succ_of_le hk⟩
      else kskEncrypt P.b (castPoly (q := P.q k) s_key) ((castPoly (q := P.q k) s_key) ^ 2) 0 0,
      rotC2s, ckC2s, rotS2c⟩ := by
    refine ⟨⟨not_not.mp hs_ok, fun k => ?_⟩, ⟨hq_c2s, hrotC2s_ok⟩, ⟨hq_c2s, hck_ok⟩,
      ⟨hq_s2c, hrotS2c_ok⟩⟩
    by_cases hk : k ≤ L_top
    · simpa only [hk, ↓reduceDIte] using hrlk_ok ⟨k, Nat.lt_succ_of_le hk⟩
    · refine ⟨0, ?_, fun _ _ => by simp⟩
      simpa only [hk, ↓reduceDIte] using isKSK_kskEncrypt P.b (castPoly (q := P.q k) s_key)
        ((castPoly (q := P.q k) s_key) ^ 2) 0 0
  exact hgood s_key _ a v_in hkeys hv_ok

/-! ### Generic Union Bound, Exact Mismatch Theorem, and Sub-Gaussian Specialization -/

/-- Generic union bound on `ckksBootstrapErrorGame`: under the hypotheses of
`decrypt_ckksBootstrap_error_le` and the accuracy budget
`E_msg / Δ_msg + ckksBootstrapErr ... / (Δ_out * Δ_msg) ≤ ε_target`, the probability that any slot
exceeds `ε_target` is at most the sum of the secret, input-phase, and digit-weighted key-error tail
bounds. -/
theorem succProbability_ckksBootstrapErrorGame_le {m b s r ℓ_out q₀ B_v : ℕ} [NeZero q₀]
    (hBv : 2 * B_v < q₀) (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : P.q (ℓ_out + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) +
        ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c ε_approx <
      (P.q ℓ_out : ℝ) / 2)
    (hbudget : E_msg / Δ_msg +
        ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c ε_approx /
          (Δ_out * Δ_msg) ≤ ε_target)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (ℓ_out + r + b + s + 1 + 1) → ℝ≥0)
    (δ_rotC2s : Fin (2 ^ m / 2) → ℝ≥0) (δ_ck : ℝ≥0) (δ_rotS2c : Fin (2 ^ m / 2) → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : inPhaseLaw.toOuterMeasure {v_in | ¬ ((∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)} ≤ δ_in)
    (hrlk : ∀ k, (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk k)
    (hrotC2s : ∀ j, (rotC2sErrLaw j).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksC2s.noiseBound : ℤ)} ≤ δ_rotC2s j)
    (hck : ckC2sErrLaw.toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksC2s.noiseBound : ℤ)} ≤ δ_ck)
    (hrotS2c : ∀ j, (rotS2cErrLaw j).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (ksS2c.noiseBound : ℤ)} ≤ δ_rotS2c j) :
    (ckksBootstrapErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target).succProbability ≤
      δ_s + δ_in +
        (∑ k : Fin (ℓ_out + r + b + s + 1 + 1), (P.ksLen k.val : ℝ≥0) * δ_rlk k) +
        (∑ j : Fin (2 ^ m / 2), (ksC2s.ℓ : ℝ≥0) * δ_rotC2s j) +
        (ksC2s.ℓ : ℝ≥0) * δ_ck +
        (∑ j : Fin (2 ^ m / 2), (ksS2c.ℓ : ℝ≥0) * δ_rotS2c j) := by
  change ((ckksBootstrapErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
    ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine toOuterMeasure_bootstrapGame_bind_le P hq_c2s hq_s2c secretLaw rlkErrLaw rotC2sErrLaw
    ckC2sErrLaw rotS2cErrLaw inPhaseLaw _ {true} _ δ_s δ_in δ_rlk δ_rotC2s δ_ck δ_rotS2c
    hs hin hrlk hrotC2s hck hrotS2c fun s_key keys a v_in hkeys hv_ok => ?_
  obtain ⟨hv_in, hz⟩ := not_not.mp hv_ok
  have hph : (⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩ :
      Ciphertext (2 ^ m) q₀).phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in := by
    simp only [Ciphertext.phase]
    ring
  have hno : ¬ ∃ j : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg)
        (castPoly (q := P.q ℓ_out) s_key)
        (ckksBootstrap P keys diags c
          ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩) j - z j‖ := fun ⟨j, hj⟩ =>
    not_le_of_gt hj ((decrypt_ckksBootstrap_error_le hBv P s_key keys hkeys diags c hBr hΔ_out
      hΔ_msg hK hdiags happrox _ v_in z hv_in hph hz hnowrap j).trans hbudget)
  simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
    hno, ↓reduceIte, le_rfl]

/-- Exact `= 1` decoding-failure bound for `ckksBootstrapErrorGame`: when the secret, input-phase,
and key-error laws are supported within the bounds of `decrypt_ckksBootstrap_error_le` for an
encoded vector `z_actual`, and some slot `j₀` has target mismatch
`ε_target + E_msg / Δ_msg + ckksBootstrapErr ... / (Δ_out * Δ_msg) < ‖z_actual j₀ - z j₀‖`,
every supported sample exceeds `ε_target` at slot `j₀`, so `succProbability = 1`. -/
theorem succProbability_ckksBootstrapErrorGame_eq_one {m b s r ℓ_out q₀ B_v : ℕ} [NeZero q₀]
    (hBv : 2 * B_v < q₀) (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : P.q (ℓ_out + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (ℓ_out + r + b + s + 1 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotC2sErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (ckC2sErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotS2cErrLaw : Fin (2 ^ m / 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (z_actual z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) +
        ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c ε_approx <
      (P.q ℓ_out : ℝ) / 2)
    (j₀ : Fin (2 ^ m / 2))
    (hmismatch : ε_target + (E_msg / Δ_msg +
        ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c ε_approx /
          (Δ_out * Δ_msg)) < ‖z_actual j₀ - z j₀‖)
    (hs_supp : ∀ s_key ∈ secretLaw.support, ∀ i : Fin (2 ^ m), |s_key.coeffs i| ≤ P.secretBound)
    (hin_supp : ∀ v_in ∈ inPhaseLaw.support,
      (∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      (∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z_actual j‖ ≤ E_msg))
    (hrlk_supp : ∀ k e, e ∈ (rlkErrLaw k).support → ∀ i, |e.coeffs i| ≤ P.kskBound)
    (hrotC2s_supp : ∀ j e, e ∈ (rotC2sErrLaw j).support → ∀ i, |e.coeffs i| ≤ ksC2s.noiseBound)
    (hck_supp : ∀ e ∈ ckC2sErrLaw.support, ∀ i, |e.coeffs i| ≤ ksC2s.noiseBound)
    (hrotS2c_supp : ∀ j e, e ∈ (rotS2cErrLaw j).support → ∀ i, |e.coeffs i| ≤ ksS2c.noiseBound) :
    (ckksBootstrapErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target).succProbability =
      1 := by
  let g := ckksBootstrapErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw rlkErrLaw rotC2sErrLaw
    ckC2sErrLaw rotS2cErrLaw inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target
  let z0 {α : Type} {μ : PMF α} {Q : α → Prop} (h : ∀ x ∈ μ.support, Q x) :
      μ.toOuterMeasure {x | ¬ Q x} ≤ 0 :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (h _ hx)).le
  have hnn : (g.toOuterMeasure {false}).toNNReal ≤
      0 + 0 + (∑ k : Fin (ℓ_out + r + b + s + 1 + 1), (P.ksLen k.val : ℝ≥0) * 0) +
        (∑ _j : Fin (2 ^ m / 2), (ksC2s.ℓ : ℝ≥0) * 0) + (ksC2s.ℓ : ℝ≥0) * 0 +
        (∑ _j : Fin (2 ^ m / 2), (ksS2c.ℓ : ℝ≥0) * 0) := by
    refine toOuterMeasure_bootstrapGame_bind_le P hq_c2s hq_s2c secretLaw rlkErrLaw rotC2sErrLaw
      ckC2sErrLaw rotS2cErrLaw inPhaseLaw _ {false} _ 0 0 (fun _ => 0) (fun _ => 0) 0 (fun _ => 0)
      (z0 hs_supp) (z0 hin_supp) (fun k => z0 (hrlk_supp k)) (fun j => z0 (hrotC2s_supp j))
      (z0 hck_supp) (fun j => z0 (hrotS2c_supp j)) fun s_key keys a v_in hkeys hv_ok => ?_
    obtain ⟨hv_in, hz⟩ := not_not.mp hv_ok
    have hph : (⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩ :
        Ciphertext (2 ^ m) q₀).phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in := by
      simp only [Ciphertext.phase]
      ring
    have herr := decrypt_ckksBootstrap_error_le hBv P s_key keys hkeys diags c hBr hΔ_out hΔ_msg
      hK hdiags happrox _ v_in z_actual hv_in hph hz hnowrap j₀
    set w := decrypt (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg) (castPoly (q := P.q ℓ_out) s_key)
      (ckksBootstrap P keys diags c
        ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩) j₀
    have htri : ‖z_actual j₀ - z j₀‖ ≤ ‖w - z_actual j₀‖ + ‖w - z j₀‖ := by
      rw [norm_sub_rev w (z_actual j₀)]
      exact norm_sub_le_norm_sub_add_norm_sub (z_actual j₀) w (z j₀)
    have hex : ∃ j : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg)
          (castPoly (q := P.q ℓ_out) s_key)
          (ckksBootstrap P keys diags c
            ⟨a, a * castPoly (q := q₀) s_key + castPoly (q := q₀) v_in⟩) j - z j‖ :=
      ⟨j₀, by linarith⟩
    simp only [pmf_norm, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
      decide_eq_false_iff_not, hex, not_true_eq_false, ↓reduceIte, le_rfl]
  have hfail : g.failProbability ≤ 0 := by
    rw [Game.failProbability, ← PMF.toOuterMeasure_apply_singleton]
    exact hnn.trans (by simp)
  exact le_antisymm (Game.succProbability_le_one g)
    (by simpa only [tsub_zero] using Game.one_sub_le_succProbability_of_failProbability_le hfail)

private theorem toOuterMeasure_polyOfCoeffLaw_le {d B : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (val : Ω → ℤ) (μ : Fin d → PMF Ω) (σ : ℝ≥0)
    (hsub : ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ i).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i)).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤
      ((d : ℝ≥0) * Real.toNNReal (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))) :
        ℝ≥0) := by
  refine (Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B hsub
    (fun ω => Negacyclic.ofCoeffs fun i => val (ω i)) {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)}
    fun ω hω hall => hω fun i => by simpa using hall i).trans_eq ?_
  rw [Fintype.card_fin, Real.toNNReal_mul (Nat.cast_nonneg d), Real.toNNReal_natCast]

/-- Exponential decoding-failure bound for `ckksBootstrapErrorGame` under independent sub-Gaussian
key-error coefficients: each polynomial error in the four key families has independent coordinates
`val (ω i)` drawn from sub-Gaussian laws with variance proxies `σ_rlk ^ 2`, `σ_rotC2s ^ 2`,
`σ_ck ^ 2`, and `σ_rotS2c ^ 2`, yielding an entrywise `ℓ_∞` union bound over all key error
coefficients. -/
theorem succProbability_ckksBootstrapErrorGame_le_of_subgaussian {m b s r ℓ_out q₀ B_v : ℕ}
    [NeZero q₀] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hBv : 2 * B_v < q₀) (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (hq_c2s : P.q (ℓ_out + r + b + s + 1) ≤ 2 ^ (ksC2s.ℓ * ksC2s.b))
    (hq_s2c : P.q ℓ_out ≤ 2 ^ (ksS2c.ℓ * ksS2c.b))
    (secretLaw inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (val : Ω → ℤ) (μ_rlk : Fin (ℓ_out + r + b + s + 1 + 1) → Fin (2 ^ m) → PMF Ω)
    (μ_rotC2s : Fin (2 ^ m / 2) → Fin (2 ^ m) → PMF Ω) (μ_ck : Fin (2 ^ m) → PMF Ω)
    (μ_rotS2c : Fin (2 ^ m / 2) → Fin (2 ^ m) → PMF Ω)
    (σ_rlk σ_rotC2s σ_ck σ_rotS2c : ℝ≥0)
    (hsub_rlk : ∀ k i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure)
    (hsub_rotC2s : ∀ j i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_rotC2s ^ 2) (μ_rotC2s j i).toMeasure)
    (hsub_ck : ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_ck ^ 2) (μ_ck i).toMeasure)
    (hsub_rotS2c : ∀ j i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ_rotS2c ^ 2) (μ_rotS2c j i).toMeasure)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg ε_target : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (z : Fin (2 ^ m / 2) → ℂ)
    (hnowrap : Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) +
        ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c ε_approx <
      (P.q ℓ_out : ℝ) / 2)
    (hbudget : E_msg / Δ_msg +
        ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c ε_approx /
          (Δ_out * Δ_msg) ≤ ε_target)
    (δ_s δ_in : ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : inPhaseLaw.toOuterMeasure {v_in | ¬ ((∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)} ≤ δ_in) :
    (ckksBootstrapErrorGame P b s r ℓ_out q₀ ksC2s ksS2c secretLaw
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (fun j => (Probability.PMF.pi (μ_rotC2s j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μ_ck).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (fun j => (Probability.PMF.pi (μ_rotS2c j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val (ω i))
      inPhaseLaw diags c (Δ_out * Δ_msg) z ε_target).succProbability ≤
      δ_s + δ_in +
        ((∑ k : Fin (ℓ_out + r + b + s + 1 + 1), P.ksLen k.val) * 2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) +
        ((2 ^ m / 2) * ksC2s.ℓ * 2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp
            (-((ksC2s.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rotC2s : ℝ) ^ 2))) +
        (ksC2s.ℓ * 2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp
            (-((ksC2s.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ck : ℝ) ^ 2))) +
        ((2 ^ m / 2) * ksS2c.ℓ * 2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp
            (-((ksS2c.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rotS2c : ℝ) ^ 2))) := by
  refine (succProbability_ckksBootstrapErrorGame_le hBv P hq_c2s hq_s2c secretLaw _ _ _ _
    inPhaseLaw diags c hBr hΔ_out hΔ_msg hK hdiags happrox z hnowrap hbudget δ_s δ_in
    _ _ _ _ hs hin
    (fun k => toOuterMeasure_polyOfCoeffLaw_le val (μ_rlk k) σ_rlk (hsub_rlk k))
    (fun j => toOuterMeasure_polyOfCoeffLaw_le val (μ_rotC2s j) σ_rotC2s (hsub_rotC2s j))
    (toOuterMeasure_polyOfCoeffLaw_le val μ_ck σ_ck hsub_ck)
    (fun j => toOuterMeasure_polyOfCoeffLaw_le val (μ_rotS2c j) σ_rotS2c (hsub_rotS2c j))).trans_eq
    ?_
  simp only [← mul_assoc, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum]

/-! ### Concrete `< 1` and `= 1` Boundary Witnesses -/

private def witCoinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ (2 ^ 2)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witCoinVal (ω i)

private theorem abs_coeffs_witCoinPolyLaw {p : Negacyclic ℤ (2 ^ 2)}
    (hp : p ∈ witCoinPolyLaw.support) (i : Fin (2 ^ 2)) : |p.coeffs i| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  simp only [witCoinVal]
  cases ω i <;> decide

private noncomputable def witCoeffs : Fin (2 ^ (1 + 1)) → ℝ :=
  let α := Real.pi / (2 : ℝ) ^ 15
  let β := -Real.pi / (2 : ℝ) ^ 19
  ![1 - β ^ 2 / 2 - α ^ 2 / 4, -α * β, -α ^ 2 / 4, 0]

open Polynomial.Chebyshev in
private theorem witCoeffs_approx (y : ℝ) (hy : |y| ≤ 1) :
    |chebSum witCoeffs y -
      Real.cos ((2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) /
        2 ^ 18)| ≤ 1 / (2 : ℝ) ^ 52 := by
  let θ := (Real.pi / (2 : ℝ) ^ 15) * y + (-Real.pi / (2 : ℝ) ^ 19)
  have hθ : (2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) / 2 ^ 18 = θ := by
    simp only [θ, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hcs : chebSum witCoeffs y = 1 - θ ^ 2 / 2 := by
    change ∑ i : Fin 4, witCoeffs i * (T ℝ (i.val : ℤ)).eval y = _
    simp only [Fin.sum_univ_four, witCoeffs, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, T_zero, T_one, T_two, θ, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      zero_mul, add_zero]
    ring
  have ⟨hlo, hhi⟩ := abs_le.mp hy
  have hθ_bd : |θ| ≤ 1 / (2 : ℝ) ^ 12 := by
    rw [abs_le]
    constructor <;> nlinarith [Real.pi_pos, Real.pi_lt_four]
  rw [hθ, hcs, abs_sub_comm]
  exact (Real.cos_bound (hθ_bd.trans (by norm_num))).trans
    (show |θ| ^ 4 * (5 / 96) ≤ 1 / (2 : ℝ) ^ 52 by
      linarith [pow_le_pow_left₀ (abs_nonneg θ) hθ_bd 4])

private theorem witErr_lt (P : LeveledParams 2) (hb : P.b = 1) (hksk : P.kskBound = 1000)
    (hsec : P.secretBound = 1) (hΔ : ∀ k, P.Δ k = (2 : ℝ) ^ 180)
    (hlen : ∀ k, P.ksLen k = 240 + 180 * k)
    (hrat : ∀ k, (P.q k : ℝ) / (P.q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 180) :
    ckksBootstrapErr P 1 1 18 0 (2 ^ 80) (2 ^ 68) ⟨1, P.ksLen 21, 1000⟩
      ⟨1, P.ksLen 0, 1000⟩ witCoeffs ((2 : ℝ) ^ 82) ((2 : ℝ) ^ 140) 10 10 (1 / (2 : ℝ) ^ 52) <
      (2 : ℝ) ^ 206 := by
  have hc0 : |witCoeffs 0| ≤ 2 := by
    simp only [witCoeffs, Fin.isValue, Matrix.cons_val_zero, abs_le]
    constructor <;> nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hc1 : |witCoeffs 1| ≤ 1 / 100 := by
    simp only [witCoeffs, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, abs_le]
    constructor <;> nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hc2 : |witCoeffs 2| ≤ 1 / 100 := by
    simp only [witCoeffs, Fin.isValue, Matrix.cons_val, abs_le]
    constructor <;> nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hc3 : witCoeffs 3 = 0 := rfl
  let E_c2s : ℝ := 2 * (((2 ^ 2 / 2 : ℕ) : ℝ) * 10 * (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82) +
    (|P.Δ 21 / (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82)| * ((2 ^ 2 / 2 : ℕ) : ℝ) +
      ((2 ^ 2 / 2 : ℕ) : ℝ) * 10) *
      (((2 ^ 2 : ℕ) : ℝ) * (P.ksLen 21 : ℝ) * ((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ) * 1000)) +
    ((2 ^ 2 : ℕ) : ℝ) * (P.ksLen 21 : ℝ) * ((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ) * 1000
  have h0 : (2 : ℝ) ^ 120 ≤ ckksChebBSGSErr P 1 1 18 E_c2s witCoeffs + P.Δ 18 * (1 / (2 : ℝ) ^ 52)
      ∧ ckksChebBSGSErr P 1 1 18 E_c2s witCoeffs + P.Δ 18 * (1 / (2 : ℝ) ^ 52) ≤ (2 : ℝ) ^ 129 := by
    simp only [E_c2s, ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr, giantHeadErr, dropErr,
      mulRescaleErr, rescaleNoise, chebQuot, chebRem, hrat, hΔ, hlen, hb, hksk, hsec,
      Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reducePow,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, ↓reduceDIte]
    norm_num
    rw [hc3]
    simp only [sub_zero, abs_zero]
    constructor <;> linarith [abs_nonneg (witCoeffs 0), abs_nonneg (witCoeffs 1),
      abs_nonneg (witCoeffs 2)]
  have hda : doubleAngleErr P 18 0 (ckksChebBSGSErr P 1 1 18 E_c2s witCoeffs +
      P.Δ 18 * (1 / (2 : ℝ) ^ 52)) ≤ (17 / 4 : ℝ) ^ 18 * (2 : ℝ) ^ 129 :=
    (doubleAngleErr_le_pow_mul P (α := 17 / 4) (E_max := (2 : ℝ) ^ 170) (by norm_num) 18 0
      ((by norm_num : (0 : ℝ) ≤ 2 ^ 120).trans h0.1) (by linarith [h0.2])
      fun k hk x h1 h2 => by
        simp only [mulRescaleErr, rescaleNoise, hrat, hΔ, hlen, hb, hksk, hsec, Nat.cast_pow,
          Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul]
        have hkR : (k : ℝ) ≤ 18 := by exact_mod_cast hk.le
        constructor <;> nlinarith [sq_nonneg x, h0.1.trans h1]).trans
      (mul_le_mul_of_nonneg_left h0.2 (by positivity))
  have hsc_pos : 0 < (2 : ℝ) ^ 140 * (((2 ^ 80 : ℕ) : ℝ) / (2 * Real.pi)) / (2 : ℝ) ^ 180 := by
    positivity
  have hsc_le : (2 : ℝ) ^ 140 * (((2 ^ 80 : ℕ) : ℝ) / (2 * Real.pi)) / (2 : ℝ) ^ 180 ≤
      (2 : ℝ) ^ 40 / 6 := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 ^ 80) (by norm_num)
      (by linarith [Real.pi_gt_three] : (6 : ℝ) ≤ 2 * Real.pi)
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hsc_abs : |(2 : ℝ) ^ 140 * (((2 ^ 80 : ℕ) : ℝ) / (2 * Real.pi)) / (2 : ℝ) ^ 180| ≤
      (2 : ℝ) ^ 40 / 6 := (abs_of_pos hsc_pos).le.trans hsc_le
  have hprod := (mul_le_mul_of_nonneg_left hda hsc_pos.le).trans
    (mul_le_mul_of_nonneg_right hsc_le (by positivity))
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  simp only [ckksBootstrapErr, E_c2s, hΔ, hlen, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
    Nat.reduceSub, Nat.reduceDiv, Nat.cast_one, Nat.cast_ofNat] at hda hprod hsc_abs ⊢
  linarith

private theorem witSetup :
    ∃ (P : LeveledParams 2) (diags : BootstrapDiags 2),
      let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 21, 1000⟩
      let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 0, 1000⟩
      P.kskBound = 1000 ∧ P.secretBound = 1 ∧ (∀ k, P.ksLen k = 240 + 180 * k) ∧
      P.q 21 ≤ 2 ^ (ksC2s.ℓ * ksC2s.b) ∧ P.q 0 ≤ 2 ^ (ksS2c.ℓ * ksS2c.b) ∧
      ((2 ^ 68 : ℕ) : ℝ) + ((2 ^ 80 : ℕ) : ℝ) * (((2 ^ 2 * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ 82 ∧
      ValidBootstrapDiags (P.Δ 21 / (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82))
        ((2 : ℝ) ^ 140 * (((2 ^ 80 : ℕ) : ℝ) / (2 * Real.pi)) / P.Δ 0) 10 10 diags ∧
      (2 : ℝ) ^ 140 * (((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 68 : ℕ) : ℝ)) +
          ckksBootstrapErr P 1 1 18 0 (2 ^ 80) (2 ^ 68) ksC2s ksS2c witCoeffs ((2 : ℝ) ^ 82)
            ((2 : ℝ) ^ 140) 10 10 (1 / (2 : ℝ) ^ 52) < (P.q 0 : ℝ) / 2 ∧
      ckksBootstrapErr P 1 1 18 0 (2 ^ 80) (2 ^ 68) ksC2s ksS2c witCoeffs ((2 : ℝ) ^ 82)
        ((2 : ℝ) ^ 140) 10 10 (1 / (2 : ℝ) ^ 52) < (2 : ℝ) ^ 206 := by
  have hrat (k : ℕ) :
      ((2 ^ (240 + 180 * k) : ℕ) : ℝ) / ((2 ^ (240 + 180 * (k + 1)) : ℕ) : ℝ) =
        1 / (2 : ℝ) ^ 180 := by
    rw [show 240 + 180 * (k + 1) = (240 + 180 * k) + 180 by omega,
      pow_add 2 (240 + 180 * k) 180, Nat.cast_mul, div_mul_eq_div_div,
      div_self (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  let P : LeveledParams 2 :=
    ⟨fun k => 2 ^ (240 + 180 * k), fun _ => by positivity, fun _ => (2 : ℝ) ^ 180,
      fun _ => by positivity, fun k => by
        rw [hrat k, one_div]
        ring,
      1, fun k => 240 + 180 * k, fun k => by simp, 1000, 1, 4⟩
  let Δ_c2s := P.Δ 21 / (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82)
  let Δ_s2c := (2 : ℝ) ^ 140 * (((2 ^ 80 : ℕ) : ℝ) / (2 * Real.pi)) / P.Δ 0
  let diags : BootstrapDiags 2 :=
    ⟨fun hi k => encode (by decide) Δ_c2s fun j => (slotToCoeffMat 2 hi).conjTranspose j (j + k),
     fun hi k => encode (by decide) Δ_s2c fun j => slotToCoeffMat 2 hi j (j + k)⟩
  have herr_lt := witErr_lt P rfl rfl rfl (fun _ => rfl) (fun _ => rfl) hrat
  have h240 : (2 : ℝ) ^ 212 < ((2 ^ (240 + 180 * 0) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num) (by decide)
  have hdiags : ValidBootstrapDiags Δ_c2s Δ_s2c 10 10 diags :=
    ⟨fun hi j k => (norm_embedInt_encode_sub_le (by decide) (by
        simp only [Δ_c2s, P]
        positivity) _ j).trans (by norm_num),
     fun hi j k => (norm_embedInt_encode_sub_le (by decide) (by
        simp only [Δ_s2c, P]
        positivity) _ j).trans (by norm_num)⟩
  refine ⟨P, diags, rfl, rfl, fun _ => rfl, P.q_le_gadget 21, P.q_le_gadget 0, by norm_num [P],
    hdiags, ?_, herr_lt⟩
  change (2 : ℝ) ^ 140 * (((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 68 : ℕ) : ℝ)) + _ <
    ((2 ^ (240 + 180 * 0) : ℕ) : ℝ) / 2
  have h210 : (2 : ℝ) ^ 140 * (((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 68 : ℕ) : ℝ)) + 2 ^ 206 < 2 ^ 212 / 2 :=
    by norm_num
  linarith

private theorem witInPhase_supp {z : Fin (2 ^ 2 / 2) → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1)
    {v_in : Negacyclic ℤ (2 ^ 2)}
    (hv : v_in ∈ (witCoinPolyLaw.map
      (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z + ·)).support) :
    (∀ i : Fin (2 ^ 2), |v_in.coeffs i| ≤ (2 ^ 68 : ℕ)) ∧
    ∀ j : Fin (2 ^ 2 / 2),
      ‖embedInt (pow_ne_zero 2 two_ne_zero) v_in j - (((2 : ℝ) ^ 67 : ℝ) : ℂ) * z j‖ ≤ 6 := by
  let hd := pow_ne_zero 2 two_ne_zero
  obtain ⟨e_in, he_in, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
  have hslot (j : Fin (2 ^ 2 / 2)) :
      ‖embedInt hd (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z + e_in) j -
        (((2 : ℝ) ^ 67 : ℝ) : ℂ) * z j‖ ≤ 6 := by
    rw [map_add, Pi.add_apply, add_sub_right_comm]
    have h1 := norm_embedInt_encode_sub_le (by decide) (by positivity : (0 : ℝ) < 2 ^ 67) z j
    have h2 := norm_embedInt_le hd e_in (B := 1)
      (fun i => by exact_mod_cast abs_coeffs_witCoinPolyLaw he_in i) j
    linarith [norm_add_le (embedInt hd (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z) j -
        (((2 : ℝ) ^ 67 : ℝ) : ℂ) * z j) (embedInt hd e_in j),
      show ((2 ^ 2 : ℕ) : ℝ) / 2 = 2 by norm_num, show ((2 ^ 2 : ℕ) : ℝ) * 1 = 4 by norm_num]
  refine ⟨fun i => Int.cast_le (R := ℝ) |>.mp ?_, hslot⟩
  simpa only [Int.cast_abs, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] using
    abs_coeffs_int_le_of_embedInt (by decide) _ (fun j => by
      have hnz : ‖(((2 : ℝ) ^ 67 : ℝ) : ℂ) * z j‖ ≤ 2 ^ 67 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 67)]
        exact mul_le_of_le_one_right (by positivity) (hz j)
      exact (norm_le_norm_sub_add _ ((((2 : ℝ) ^ 67 : ℝ) : ℂ) * z j)).trans
        ((add_le_add (hslot j) hnz).trans (by norm_num))) i

-- Witness 1: non-collapsed `< 1` instantiation of `succProbability_ckksBootstrapErrorGame_le`
-- (sub-Gaussian form) at `m = 2` (`d = 4`, 2 slots), `b = s = 1, r = 18, ℓ_out = 0, L_top = 21`,
-- uniform masks, fair `±1` coin secret, fresh input noise, and key errors (`σ = 1`,
-- `B_ksk = 1000`), nonzero target `z = ![1, -1]`, and `ε_target = 3 / 4` (`< 1 = ‖z j‖`,
-- excluding constant-zero decoding).
private example :
    ∃ (P : LeveledParams 2) (diags : BootstrapDiags 2),
      let z : Fin (2 ^ 2 / 2) → ℂ := ![(1 : ℂ), -1]
      let inPhaseLaw := witCoinPolyLaw.map (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z + ·)
      (ckksBootstrapErrorGame P 1 1 18 0 (2 ^ 80) ⟨1, P.ksLen 21, 1000⟩ ⟨1, P.ksLen 0, 1000⟩
        witCoinPolyLaw (fun _ => witCoinPolyLaw) (fun _ => witCoinPolyLaw) witCoinPolyLaw
        (fun _ => witCoinPolyLaw) inPhaseLaw diags witCoeffs ((2 : ℝ) ^ 140 * (2 : ℝ) ^ 67) z
        (3 / 4)).succProbability < 1 := by
  obtain ⟨P, diags, hksk, hsec, hlen, hq_c2s, hq_s2c, hK, hdiags, hnw, herr_lt⟩ := witSetup
  refine ⟨P, diags, ?_⟩
  intro z inPhaseLaw
  let hsg := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hbud : (6 : ℝ) / 2 ^ 67 + ckksBootstrapErr P 1 1 18 0 (2 ^ 80) (2 ^ 68)
      ⟨1, P.ksLen 21, 1000⟩ ⟨1, P.ksLen 0, 1000⟩ witCoeffs ((2 : ℝ) ^ 82) ((2 : ℝ) ^ 140) 10 10
      (1 / (2 : ℝ) ^ 52) / ((2 : ℝ) ^ 140 * 2 ^ 67) ≤ 3 / 4 := by
    linarith [div_lt_div_of_pos_right herr_lt (by positivity : (0 : ℝ) < 2 ^ 140 * 2 ^ 67),
      show (6 : ℝ) / 2 ^ 67 + 2 ^ 206 / (2 ^ 140 * 2 ^ 67) < 3 / 4 by norm_num]
  let u := PMF.uniformOfFintype Bool
  have hbd := succProbability_ckksBootstrapErrorGame_le_of_subgaussian (q₀ := 2 ^ 80)
    (B_v := 2 ^ 68) (by norm_num) P hq_c2s hq_s2c witCoinPolyLaw inPhaseLaw witCoinVal
    (fun _ _ => u) (fun _ _ => u) (fun _ => u) (fun _ _ => u) 1 1 1 1
    (fun _ _ => hsg) (fun _ _ => hsg) (fun _ => hsg) (fun _ _ => hsg) diags witCoeffs
    (by positivity) (by positivity) (by positivity) hK hdiags witCoeffs_approx z hnw hbud 0 0
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp =>
      not_not.mpr fun i => by
        simpa only [hsec, Nat.cast_one] using abs_coeffs_witCoinPolyLaw hp i).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp =>
      not_not.mpr (witInPhase_supp (fun j => by fin_cases j <;> simp [z]) hp)).le
  simp only [show ((Probability.PMF.pi fun _ : Fin (2 ^ 2) => u).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoinVal (ω i)) = witCoinPolyLaw from rfl] at hbd
  refine lt_of_le_of_lt hbd ?_
  have hsum : ∑ k : Fin 22, (240 + 180 * k.val) = 46860 := by decide
  simp only [hksk, hlen, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceDiv, zero_add]
  rw [hsum, ← NNReal.coe_lt_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity),
    show -((1001 : ℝ) ^ 2) / (2 * 1 ^ 2) = -((1001 : ℝ) ^ 2 / 2) by norm_num, Real.exp_neg,
    ← div_eq_mul_inv]
  have hpos := Real.exp_pos ((1001 : ℝ) ^ 2 / 2)
  field_simp
  nlinarith [Real.add_one_lt_exp (x := (1001 : ℝ) ^ 2 / 2) (by norm_num)]

-- Witness 2: non-collapsed `= 1` negative witness at `m = 2` (`d = 4`, 2 slots), uniform masks,
-- fair `±1` coin secret, fresh input noise, and key errors (single-slot mismatch
-- `z_actual = ![1, -1]`, target `z = ![3, -1]`, `ε_target = 3 / 4`), showing
-- `ckksBootstrapErrorGame` achieves probability `1` via
-- `succProbability_ckksBootstrapErrorGame_eq_one`.
private example :
    ∃ (P : LeveledParams 2) (diags : BootstrapDiags 2),
      let z_actual : Fin (2 ^ 2 / 2) → ℂ := ![(1 : ℂ), -1]
      let z : Fin (2 ^ 2 / 2) → ℂ := ![(3 : ℂ), -1]
      let inPhaseLaw :=
        witCoinPolyLaw.map (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z_actual + ·)
      (ckksBootstrapErrorGame P 1 1 18 0 (2 ^ 80) ⟨1, P.ksLen 21, 1000⟩ ⟨1, P.ksLen 0, 1000⟩
        witCoinPolyLaw (fun _ => witCoinPolyLaw) (fun _ => witCoinPolyLaw) witCoinPolyLaw
        (fun _ => witCoinPolyLaw) inPhaseLaw diags witCoeffs ((2 : ℝ) ^ 140 * (2 : ℝ) ^ 67) z
        (3 / 4)).succProbability = 1 := by
  obtain ⟨P, diags, hksk, hsec, -, hq_c2s, hq_s2c, hK, hdiags, hnw, herr_lt⟩ := witSetup
  refine ⟨P, diags, ?_⟩
  intro z_actual z inPhaseLaw
  have hnorm : ‖z_actual ⟨0, by decide⟩ - z ⟨0, by decide⟩‖ = 2 := by
    change ‖(1 : ℂ) - 3‖ = 2
    rw [show (1 : ℂ) - 3 = -(2 : ℂ) by ring, norm_neg, Complex.norm_ofNat]
  have hmis : (3 / 4 : ℝ) + ((6 : ℝ) / (2 : ℝ) ^ 67 +
      ckksBootstrapErr P 1 1 18 0 (2 ^ 80) (2 ^ 68) ⟨1, P.ksLen 21, 1000⟩ ⟨1, P.ksLen 0, 1000⟩
        witCoeffs ((2 : ℝ) ^ 82) ((2 : ℝ) ^ 140) 10 10 (1 / (2 : ℝ) ^ 52) /
        ((2 : ℝ) ^ 140 * (2 : ℝ) ^ 67)) <
        ‖z_actual ⟨0, by decide⟩ - z ⟨0, by decide⟩‖ := by
    have hdiv := div_lt_div_of_pos_right herr_lt (by positivity : (0 : ℝ) < 2 ^ 140 * 2 ^ 67)
    rw [hnorm]
    linarith [show (3 / 4 : ℝ) + (6 / 2 ^ 67 + 2 ^ 206 / (2 ^ 140 * 2 ^ 67)) < 2 by norm_num]
  exact succProbability_ckksBootstrapErrorGame_eq_one (q₀ := 2 ^ 80) (B_v := 2 ^ 68) (by norm_num)
    P hq_c2s hq_s2c witCoinPolyLaw (fun _ => witCoinPolyLaw) (fun _ => witCoinPolyLaw)
    witCoinPolyLaw (fun _ => witCoinPolyLaw) inPhaseLaw diags witCoeffs (by positivity)
    (by positivity) (by positivity) hK hdiags witCoeffs_approx z_actual z hnw ⟨0, by decide⟩ hmis
    (fun _ hp i => by simpa only [hsec, Nat.cast_one] using abs_coeffs_witCoinPolyLaw hp i)
    (fun _ hv => witInPhase_supp (fun j => by fin_cases j <;> simp [z_actual]) hv)
    (fun _ _ hp i => (abs_coeffs_witCoinPolyLaw hp i).trans (by omega))
    (fun _ _ hp i => (abs_coeffs_witCoinPolyLaw hp i).trans (by norm_num))
    (fun _ hp i => (abs_coeffs_witCoinPolyLaw hp i).trans (by norm_num))
    (fun _ _ hp i => (abs_coeffs_witCoinPolyLaw hp i).trans (by norm_num))

end Cslib.Crypto.RLWE.CKKS
