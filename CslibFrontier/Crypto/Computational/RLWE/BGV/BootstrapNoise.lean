/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Bootstrap
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Game and Sub-Gaussian Bounds for BGV Bootstrapping

Extends `CslibFrontier/Crypto/Computational/RLWE/BGV/Bootstrap.lean` with a key-sampling law, a
probabilistic decoding-error game, generic four-tail union bounds, sub-Gaussian coefficient tail
specialization, and exact `= 1` modular wrap-around shift sharpness for full-polynomial BGV
bootstrapping (background: [BrakerskiGentryVaikuntanathan2014], [Gentry2009],
[GentryHaleviSmart2012b], [Hoeffding1963], [Vershynin2018]):

1. **Key sampling and decoding-error game** (`bgvBootstrapKeyLaw`,
   `bgvBootstrapDecodeErrorGame`): samples the base-`2 ^ b` `p ^ (e + r)`-scaled relinearization
   key via `RLWE.kskLaw` and the `d` per-coefficient bootstrapping ciphertexts via
   `Probability.PMF.pi` and `BGV.encryptLaw` (with uniform masks and independent integer error
   laws, conditional on the secrets `(s_in, s_out)`), pairs them with a sampled input ciphertext
   encrypting `m` modulo `p ^ e` via `BGV.encryptLaw`, runs `bgvBootstrap`, and checks whether
   `BGV.decrypt (p ^ e) (castPoly s_out)` disagrees with `m`.
2. **Generic four-tail union bound and sub-Gaussian specialization**
   (`succProbability_bgvBootstrapDecodeErrorGame_le`,
   `succProbability_bgvBootstrapDecodeErrorGame_le_of_subgaussian`): bounds the failure
   probability by `δ_s + δ_in + ksLen * δ_rlk + d * δ_bk` via `bgvBootstrap_decrypt_eq` under the
   quotient margin `hmargin` and `2 * bgvBootstrapNoise ... < Q`, and specializes to independent
   sub-Gaussian integer coefficient laws via
   `Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian`.
3. **Exact `= 1` modular wrap-around sharpness**
   (`succProbability_bgvBootstrapDecodeErrorGame_shift_eq_one`): shifting any bounded input error
   law by `((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ d)` when `¬ p ^ e ∣ q_in` and `[NeZero d]`
   causes `bgvBootstrap` to recover `m - ((q_in % p ^ e : ℕ) : ZMod (p ^ e)) • 1 ≠ m` on every
   supported draw, forcing failure probability exactly `1`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BGV/Bootstrap.lean` (deterministic
  full-polynomial BGV bootstrapping and worst-case `ℓ_∞` noise bound `bgvBootstrapNoise`),
  `CslibFrontier/Crypto/Computational/RLWE/BGV/Concrete.lean` (concrete single-ciphertext and
  leveled BGV failure bounds without bootstrapping), and
  `CslibFrontier/Crypto/Computational/RLWE/BGV/RNS.lean` (deterministic pure-RNS BGV without
  bootstrapping).
* Both self-bootstrapping (`secretOutLaw = PMF.pure`) and key-switching bootstrapping (arbitrary
  `secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d)`) are covered; because
  `bgvBootstrap_decrypt_eq` places no `ℓ_∞` bound on `s_out`, no tail bound on `secretOutLaw` is
  needed. Conditional on `(s_in, s_out)`, the masks and integer errors of `rlk`, `bk`, and `ct_in`
  are sampled independently.
* Noise propagation feeds entrywise `ℓ_∞` tails into the deterministic worst-case margin `hmargin`
  (unsatisfiable when `r = 0`, or when `p = 2` and `r = 1`, whenever `0 < q₀` or `1 ≤ e`) and
  `bgvBootstrapNoise` envelope.
* Sub-Gaussian theorems require no positivity side condition on `σ_s, σ_in, σ_rlk, σ_bk : ℝ≥0`:
  at `σ = 0`, Lean's division-by-zero convention yields `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`,
  giving a valid (trivial) upper bound matching `HasSubgaussianMGF`.
* Computational circular-security reductions, variance/central-limit noise propagation, and
  packed-slot `CoeffToSlot` / `SlotToCoeff` transforms are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvBootstrapKeyLaw`: joint sampling law of the `p ^ (e + r)`-scaled
  relinearization key and `d` per-coefficient bootstrapping ciphertexts via `RLWE.kskLaw` and
  `BGV.encryptLaw`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrapDecodeErrorGame`: probabilistic decoding-error game running
  `bgvBootstrap` and `BGV.decrypt` on sampled secrets, bootstrapping keys, and input ciphertext.

## Main results

* `Cslib.Crypto.RLWE.BGV.succProbability_bgvBootstrapDecodeErrorGame_le`: four-tail union bound
  `δ_s + δ_in + ksLen * δ_rlk + d * δ_bk` on `bgvBootstrapDecodeErrorGame`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvBootstrapDecodeErrorGame_le_of_subgaussian`:
  exponential sub-Gaussian tail specialization for independent coefficient error laws.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvBootstrapDecodeErrorGame_shift_eq_one`: exact `= 1`
  modular wrap-around sharpness under input error shift
  `((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ d)`.

## References

Background references only.

* [Zvika Brakerski, Craig Gentry, and Vinod Vaikuntanathan, *(Leveled) Fully Homomorphic
  Encryption without Bootstrapping*, ACM Transactions on Computation Theory, vol. 6, no. 3,
  pp. 1--36, 2014 (conference version in ITCS 2012, pp. 309--325; Cryptology ePrint Archive,
  Paper 2011/277)][BrakerskiGentryVaikuntanathan2014].
* [Craig Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*, Proceedings of the
  Forty-First Annual ACM Symposium on Theory of Computing, STOC '09, pp. 169--178, ACM,
  2009][Gentry2009].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Homomorphic Evaluation of the AES Circuit*,
  Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417,
  pp. 850--867, Springer, 2012 (full version: Cryptology ePrint Archive, Paper
  2012/099)][GentryHaleviSmart2012b].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability ProbabilityTheory
open scoped NNReal

/-! ### 1. Key-Sampling Law and Decoding-Error Game -/

/-- Joint sampling law of BGV bootstrapping keys `(rlk, bk)` under secrets `(s_in, s_out)` at
modulus `Q` and extended plaintext modulus `p ^ (e + r)`: samples a base-`2 ^ b` relinearization
key `rlk` for `castPoly s_out ^ 2 → castPoly s_out` via `RLWE.kskLaw` with `p ^ (e + r)`-scaled
integer errors from `rlkErrLaw`, and independently samples `d` per-coefficient bootstrapping
ciphertexts `bk j` encrypting `(s_in.coeffs j : ZMod (p ^ (e + r))) • 1` via `BGV.encryptLaw`
with integer errors from `bkErrLaw`. -/
@[expose] noncomputable def bgvBootstrapKeyLaw {d : ℕ} (Q : ℕ) [NeZero Q]
    (p e r b ksLen : ℕ) (s_in s_out : Negacyclic ℤ d)
    (rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d)) :
    PMF (KeySwitchKey d Q ksLen × (Fin d → Ciphertext d Q)) := do
  let sOut : Negacyclic (ZMod Q) d := castPoly s_out
  let rlk ← kskLaw ksLen b
    ((rlkErrLaw.map (castPoly (q := Q))).map ((p ^ (e + r) : ZMod Q) • ·)) sOut (sOut ^ 2)
  let bk ← Probability.PMF.pi fun j : Fin d =>
    encryptLaw (t := p ^ (e + r)) (bkErrLaw.map (castPoly (q := Q))) sOut
      ((s_in.coeffs j : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))
  return (rlk, bk)

/-- Probabilistic decoding-error game for full-polynomial BGV bootstrapping: samples `s_in` from
`secretInLaw`, `s_out` from `secretOutLaw s_in` (supporting both self-bootstrapping via `PMF.pure`
and key-switching bootstrapping via an independent law), keys `(rlk, bk)` from
`bgvBootstrapKeyLaw`, and a BGV ciphertext `ct_in` encrypting `m` modulo `p ^ e` under
`castPoly s_in` via `BGV.encryptLaw` with integer error from `inErrLaw`; runs `bgvBootstrap` and
returns `true` iff `BGV.decrypt (p ^ e) (castPoly s_out)` disagrees with `m`. -/
@[expose] noncomputable def bgvBootstrapDecodeErrorGame {d : ℕ} (q_in q₀ Q : ℕ)
    [NeZero q_in] [NeZero Q] (p e r b ksLen : ℕ)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d) : Game := do
  let s_in ← secretInLaw
  let s_out ← secretOutLaw s_in
  let (rlk, bk) ← bgvBootstrapKeyLaw Q p e r b ksLen s_in s_out rlkErrLaw bkErrLaw
  let ct_in ← encryptLaw (t := p ^ e) (inErrLaw.map (castPoly (q := q_in))) (castPoly s_in) m
  let ct_out := bgvBootstrap (q₀ := q₀) p e r b ksLen rlk bk ct_in
  return decide (decrypt (p ^ e) (castPoly s_out) ct_out ≠ m)

/-! ### 2. Shared Private Tail, Margin, and Sub-Gaussian Helpers -/

private theorem toOuterMeasure_pi_uniform_err_bad_le {n d : ℕ} {α β : Type*} [Fintype α]
    [Nonempty α] [Finite β] (errLaw : PMF (Negacyclic ℤ d)) (B : ℕ) {δ : ℝ≥0}
    (herr : errLaw.toOuterMeasure {e | ¬ ∀ k, |e.coeffs k| ≤ (B : ℤ)} ≤ δ)
    (f : Fin n → α → Negacyclic ℤ d → β) (P : Fin n → β → Negacyclic ℤ d → Prop)
    (hf : ∀ j a e, P j (f j a e) e) :
    (Probability.PMF.pi fun j : Fin n =>
      (PMF.uniformOfFintype α).bind fun a => errLaw.bind fun e => PMF.pure (f j a e)).toOuterMeasure
        {x | ¬ ∀ j, ∃ e, P j (x j) e ∧ ∀ k, |e.coeffs k| ≤ (B : ℤ)} ≤
      (((n : ℝ≥0) * δ : ℝ≥0) : ENNReal) := by
  let bad (j : Fin n) : Set β := {y | ¬ ∃ e, P j y e ∧ ∀ k, |e.coeffs k| ≤ (B : ℤ)}
  have hsub : {x : Fin n → β | ¬ ∀ j, ∃ e, P j (x j) e ∧ ∀ k, |e.coeffs k| ≤ (B : ℤ)} ⊆
      {x | ∃ j, x j ∈ bad j} := fun _ h => not_forall.mp h
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((Probability.PMF.toOuterMeasure_pi_exists_le _ bad).trans ?_)
  have hcoord (j : Fin n) :
      ((PMF.uniformOfFintype α).bind fun a =>
        errLaw.bind fun e => PMF.pure (f j a e)).toOuterMeasure (bad j) ≤ (δ : ENNReal) := by
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (PMF.toOuterMeasure_bind_le_add errLaw _ _ _ 0 fun e _ he => ?_).trans
        (by simpa only [add_zero] using herr)
    have hmem : f j a e ∉ bad j := not_not.mpr ⟨e, hf j a e, not_not.mp he⟩
    simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right hmem, le_rfl]
  calc ∑ j : Fin n, _ ≤ ∑ _j : Fin n, (δ : ENNReal) := Finset.sum_le_sum fun j _ => hcoord j
    _ = (((n : ℝ≥0) * δ : ℝ≥0) : ENNReal) := by simp

private theorem pos_q₀_of_hmargin {d q_in q₀ p e r B_s B_v : ℕ} [NeZero q_in]
    (hp : p.Prime) (he : 0 < e)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * (B_v : ℤ) +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (d : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ)) : 0 < q₀ := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  subst h0
  have hpe : (2 : ℤ) ≤ (p ^ e : ℤ) := by
    exact_mod_cast hp.two_le.trans (Nat.le_self_pow he.ne' p)
  have hqin : (0 : ℤ) < (q_in : ℤ) := Nat.cast_pos.mpr (NeZero.pos q_in)
  have h1 : (1 : ℤ) ≤ 1 + (d : ℤ) * B_s := by
    linarith [mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg B_s)]
  have hqp : 2 * (q_in : ℤ) ≤ (q_in : ℤ) * (p ^ e : ℤ) := by nlinarith
  have hnum : 2 * (q_in : ℤ) ≤ (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s) := by nlinarith
  have hdiv : (1 : ℤ) ≤ ((q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ)) :=
    Int.le_ediv_of_mul_le (by positivity) (by linarith)
  have hpr : (0 : ℤ) < (p ^ r : ℤ) := pow_pos (Nat.cast_pos.mpr hp.pos) r
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, add_zero] at hmargin
  nlinarith

private theorem hmargin_of_linf {d q_in q₀ p e r B_s B_v : ℕ} {s_in : Negacyclic ℤ d}
    (hs : ∀ k, |s_in.coeffs k| ≤ (B_s : ℤ))
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * (B_v : ℤ) +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (d : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ)) :
    2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * (B_v : ℤ) +
      (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
      (q₀ : ℤ) * (1 + ∑ l : Fin d, |s_in.coeffs l|) ≤
      2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ) := by
  have hsum : ∑ l : Fin d, |s_in.coeffs l| ≤ (d : ℤ) * B_s :=
    (Finset.sum_le_sum fun l _ => hs l).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hmul : (q₀ : ℤ) * (1 + ∑ l : Fin d, |s_in.coeffs l|) ≤
      (q₀ : ℤ) * (1 + (d : ℤ) * B_s) :=
    mul_le_mul_of_nonneg_left (by linarith) (Int.natCast_nonneg q₀)
  linarith

private theorem toOuterMeasure_bgvBootstrapGame_bind_le
    {d q_in Q p e r b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d)) (ev : Set Bool)
    (δ_s δ_in δ_rlk δ_bk : ℝ≥0)
    (hs : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_rlk)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk)
    (pred : Negacyclic ℤ d → Negacyclic ℤ d → KeySwitchKey d Q ksLen →
      (Fin d → Ciphertext d Q) → Negacyclic (ZMod q_in) d → Negacyclic ℤ d → Bool)
    (hgood : ∀ s_in s_out rlk bk a e_in,
      (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (∃ e_rlk : Fin ksLen → Negacyclic ℤ d,
        IsKSK b (castPoly s_out) (castPoly s_out ^ 2) rlk
          (fun j => (p ^ (e + r) : ℤ) • e_rlk j) ∧
        ∀ j k, |(e_rlk j).coeffs k| ≤ (kskBd : ℤ)) →
      (∃ e_bk : Fin d → Negacyclic ℤ d,
        (∀ j, (bk j).phase (castPoly s_out) =
          castPoly (centerLiftPoly ((s_in.coeffs j : ZMod (p ^ (e + r))) •
            (1 : Negacyclic (ZMod (p ^ (e + r))) d)) + (p ^ (e + r) : ℤ) • e_bk j)) ∧
        ∀ j k, |(e_bk j).coeffs k| ≤ (B_bk : ℤ)) →
      (∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)) →
      pred s_in s_out rlk bk a e_in ∉ ev) :
    (secretInLaw.bind fun s_in =>
      (secretOutLaw s_in).bind fun s_out =>
        (bgvBootstrapKeyLaw Q p e r b ksLen s_in s_out rlkErrLaw bkErrLaw).bind fun keys =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q_in) d)).bind fun a =>
            inErrLaw.bind fun e_in =>
              PMF.pure (pred s_in s_out keys.1 keys.2 a e_in)).toOuterMeasure ev ≤
      ((δ_s + δ_in + (ksLen : ℝ≥0) * δ_rlk + (d : ℝ≥0) * δ_bk : ℝ≥0) : ENNReal) := by
  have hsum : ((δ_s + δ_in + (ksLen : ℝ≥0) * δ_rlk + (d : ℝ≥0) * δ_bk : ℝ≥0) : ENNReal) =
      (δ_s : ENNReal) + (((ksLen : ℝ≥0) * δ_rlk : ℝ≥0) : ENNReal) +
        (((d : ℝ≥0) * δ_bk : ℝ≥0) : ENNReal) + (δ_in : ENNReal) := by
    simp only [ENNReal.coe_add]
    ac_rfl
  rw [hsum, add_assoc, add_assoc]
  refine (PMF.toOuterMeasure_bind_le_add secretInLaw _ _ ev _ fun s_in _ hs_ok => ?_).trans
    (add_le_add hs le_rfl)
  refine PMF.toOuterMeasure_bind_le _ _ _ fun s_out => ?_
  simp only [bgvBootstrapKeyLaw, kskLaw, encryptLaw_map_castPoly, pmf_norm, ← Nat.cast_pow,
    ← castPoly_smul_nat]
  refine (PMF.toOuterMeasure_bind_le_add _ _ _ ev _ fun f_rlk _ hrlk_ok => ?_).trans
    (add_le_add (toOuterMeasure_pi_uniform_err_bad_le rlkErrLaw kskBd hrlk
      (fun j a e_j => (a, a * castPoly s_out +
        (2 ^ (j.val * b) : ZMod Q) • (castPoly s_out) ^ 2 +
        castPoly (((p ^ (e + r) : ℕ) : ℤ) • e_j)))
      (fun j c e_j => (⟨c.1, c.2⟩ : Ciphertext d Q).phase (castPoly s_out) =
        (2 ^ (j.val * b) : ZMod Q) • (castPoly s_out) ^ 2 +
          castPoly (((p ^ (e + r) : ℕ) : ℤ) • e_j))
      fun j a e_j => by
        simp only [Ciphertext.phase]
        ring) le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add _ _ _ ev _ fun bk _ hbk_ok => ?_).trans
    (add_le_add (toOuterMeasure_pi_uniform_err_bad_le bkErrLaw B_bk hbk
      (fun j a e_j => encrypt (p ^ (e + r)) (castPoly s_out) a e_j
        ((s_in.coeffs j : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d)))
      (fun j ct e_j => ct.phase (castPoly s_out) = castPoly (centerLiftPoly
        ((s_in.coeffs j : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d)) +
        ((p ^ (e + r) : ℕ) : ℤ) • e_j))
      fun j a e_j => phase_encrypt (p ^ (e + r)) (castPoly s_out) a e_j _) le_rfl)
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    (PMF.toOuterMeasure_bind_le_add inErrLaw _ _ ev 0 fun e_in _ hin_ok => ?_).trans
      (by simpa only [add_zero] using hin)
  choose e_rlk hrlk_ph hrlk_bd using not_not.mp hrlk_ok
  choose e_bk hbk_ph hbk_bd using not_not.mp hbk_ok
  have hnot := hgood s_in s_out ⟨fun j => ⟨(f_rlk j).1, (f_rlk j).2⟩⟩ bk a e_in (not_not.mp hs_ok)
    ⟨e_rlk, hrlk_ph, hrlk_bd⟩ ⟨e_bk, hbk_ph, hbk_bd⟩ (not_not.mp hin_ok)
  simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, le_rfl]

/-! ### 3. Four-Tail Union Bound, Sub-Gaussian Specialization, and Wrap-Around Sharpness -/

/-- Four-tail union bound for `bgvBootstrapDecodeErrorGame`: under prime `p`,
`q₀ ≡ q_in [MOD p ^ e]`, `Nat.Coprime p Q`, `Q ≤ 2 ^ (ksLen * b)`, the scaled quotient margin
`hmargin`, and `2 * bgvBootstrapNoise ... < Q`, the decoding-failure probability is at most
`δ_s + δ_in + ksLen * δ_rlk + d * δ_bk` (deriving `0 < q₀` from `hmargin` when `e ≥ 1`, while
`e = 0` is trivial in `ZMod 1`). -/
theorem succProbability_bgvBootstrapDecodeErrorGame_le
    {d q_in q₀ Q p e r b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (hp : p.Prime) (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in : ℕ) : ℤ) +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (d : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvBootstrapNoise d p e r b ksLen kskBd B_bk q₀ < Q)
    (δ_s δ_in δ_rlk δ_bk : ℝ≥0)
    (hs : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_rlk)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk) :
    (bgvBootstrapDecodeErrorGame q_in q₀ Q p e r b ksLen secretInLaw secretOutLaw
      inErrLaw rlkErrLaw bkErrLaw m).succProbability ≤
      δ_s + δ_in + (ksLen : ℝ≥0) * δ_rlk + (d : ℝ≥0) * δ_bk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simp only [bgvBootstrapDecodeErrorGame, encryptLaw_map_castPoly]
  simp only [pmf_norm]
  refine toOuterMeasure_bgvBootstrapGame_bind_le (Q := Q) (p := p) (e := e) (r := r) (b := b)
    (ksLen := ksLen) secretInLaw secretOutLaw inErrLaw rlkErrLaw bkErrLaw {true}
    δ_s δ_in δ_rlk δ_bk hs hin hrlk hbk
    (fun s_in s_out rlk bk a e_in =>
      decide (decrypt (p ^ e) (castPoly s_out)
        (bgvBootstrap (q₀ := q₀) p e r b ksLen rlk bk
          (encrypt (p ^ e) (castPoly s_in) a e_in m)) ≠ m))
    fun s_in s_out rlk bk a e_in hs_in ⟨e_rlk, hrlk_ok, he_rlk⟩ ⟨e_bk, hbk_ok, he_bk⟩ he_in => by
      have hdec : decrypt (p ^ e) (castPoly s_out)
          (bgvBootstrap (q₀ := q₀) p e r b ksLen rlk bk
            (encrypt (p ^ e) (castPoly s_in) a e_in m)) = m := by
        cases e with
        | zero =>
          have : Subsingleton (ZMod (p ^ 0)) := by
            rw [pow_zero]
            infer_instance
          ext k
          exact Subsingleton.elim _ _
        | succ e' =>
          have : NeZero (p ^ (e' + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
          exact bgvBootstrap_decrypt_eq (NeZero.pos q_in)
            (pos_q₀_of_hmargin hp (Nat.succ_pos e') hmargin) hp hmod hcop hQ_len s_in s_out hs_in
            rlk e_rlk hrlk_ok he_rlk bk e_bk hbk_ok he_bk
            (encrypt (p ^ (e' + 1)) (castPoly s_in) a e_in m)
            (centerLiftPoly m + ((p ^ (e' + 1) : ℕ) : ℤ) • e_in) m
            (phase_encrypt (p ^ (e' + 1)) (castPoly s_in) a e_in m)
            (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
            (abs_encrypt_phase_le m he_in) (hmargin_of_linf hs_in hmargin) hQ
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not, hdec]

/-- Sub-Gaussian tail specialization for `bgvBootstrapDecodeErrorGame`: when `s_in`, `e_in`, and
each entry of `rlk` and `bk` draw `d` independent sub-Gaussian integer coefficients with variance
proxies `σ_s ^ 2, σ_in ^ 2, σ_rlk ^ 2, σ_bk ^ 2`, failure probability is at most the weighted sum
of the four exponential coefficient tails. -/
theorem succProbability_bgvBootstrapDecodeErrorGame_le_of_subgaussian
    {d q_in q₀ Q p e r b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
    {Ω_s Ω_in Ω_rlk Ω_bk : Type*}
    [Finite Ω_s] [Finite Ω_in] [Finite Ω_rlk] [Finite Ω_bk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    (hp : p.Prime) (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (μ_s : Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (μ_in : Fin d → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_rlk : Fin d → PMF Ω_rlk) (val_rlk : Ω_rlk → ℤ) (σ_rlk : ℝ≥0)
    (μ_bk : Fin d → PMF Ω_bk) (val_bk : Ω_bk → ℤ) (σ_bk : ℝ≥0)
    (hsub_s : ∀ k : Fin d, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s k).toMeasure)
    (hsub_in : ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in k).toMeasure)
    (hsub_rlk : ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk k).toMeasure)
    (hsub_bk : ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k).toMeasure)
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in : ℕ) : ℤ) +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (d : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvBootstrapNoise d p e r b ksLen kskBd B_bk q₀ < Q) :
    (bgvBootstrapDecodeErrorGame q_in q₀ Q p e r b ksLen
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun k => val_s (ω k))
      secretOutLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun k => val_in (ω k))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun k => val_rlk (ω k))
      ((Probability.PMF.pi μ_bk).map fun ω => Negacyclic.ofCoeffs fun k => val_bk (ω k))
      m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
      (ksLen : ℝ≥0) * Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
      (d : ℝ≥0) * Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_bk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) :=
  succProbability_bgvBootstrapDecodeErrorGame_le hp hmod hcop hQ_len _ secretOutLaw _ _ _ m
    hmargin hQ _ _ _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s hsub_s)
    (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in hsub_in)
    (toOuterMeasure_polyOfCoeffLaw_le μ_rlk val_rlk σ_rlk kskBd hsub_rlk)
    (toOuterMeasure_polyOfCoeffLaw_le μ_bk val_bk σ_bk B_bk hsub_bk)

/-- Exact `= 1` modular wrap-around sharpness for `bgvBootstrapDecodeErrorGame`: shifting any
bounded input error law by `((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ d)` when `¬ p ^ e ∣ q_in`
and `[NeZero d]` causes the input ciphertext to wrap modulo `q_in` to
`m - ((q_in % p ^ e : ℕ) : ZMod (p ^ e)) • 1 ≠ m`, so `bgvBootstrap` recovers that wrong plaintext
on every supported draw and failure probability is `1`. -/
theorem succProbability_bgvBootstrapDecodeErrorGame_shift_eq_one
    {d q_in q₀ Q p e r b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero d] [NeZero q_in] [NeZero Q]
    (hp : p.Prime) (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b)) (hdvd : ¬ p ^ e ∣ q_in)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin :
      2 * (p ^ r : ℤ) *
        ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in + q_in % p ^ e : ℕ) : ℤ) +
          (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (d : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvBootstrapNoise d p e r b ksLen kskBd B_bk q₀ < Q)
    (hs : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := ((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ d)
    (bgvBootstrapDecodeErrorGame q_in q₀ Q p e r b ksLen secretInLaw secretOutLaw
      (inErrLaw.map (· + e_shift)) rlkErrLaw bkErrLaw m).succProbability = 1 := by
  intro e_shift
  have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 => hdvd (by simp [h0])
  have hq₀ : 0 < q₀ := pos_q₀_of_hmargin hp he_pos hmargin
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hle : (bgvBootstrapDecodeErrorGame q_in q₀ Q p e r b ksLen secretInLaw secretOutLaw
      (inErrLaw.map (· + e_shift)) rlkErrLaw bkErrLaw m).toOuterMeasure {false} ≤ 0 := by
    simp only [bgvBootstrapDecodeErrorGame, encryptLaw_map_castPoly]
    simp only [pmf_norm]
    refine (toOuterMeasure_bgvBootstrapGame_bind_le (Q := Q) (p := p) (e := e) (r := r) (b := b)
      (ksLen := ksLen) secretInLaw secretOutLaw inErrLaw rlkErrLaw bkErrLaw {false}
      0 0 0 0 hs hin hrlk hbk
      (fun s_in s_out rlk bk a e_in =>
        decide (decrypt (p ^ e) (castPoly s_out)
          (bgvBootstrap (q₀ := q₀) p e r b ksLen rlk bk
            (encrypt (p ^ e) (castPoly s_in) a (e_in + e_shift) m)) ≠ m))
      fun s_in s_out rlk bk a e_in hs_in ⟨e_rlk, hrlk_ok, he_rlk⟩ ⟨e_bk, hbk_ok, he_bk⟩
          he_in => by
        let w : Negacyclic ℤ d :=
          centerLiftPoly m + ((p ^ e : ℕ) : ℤ) • e_in -
            ((q_in % p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ d)
        let m' : Negacyclic (ZMod (p ^ e)) d := m - ((q_in % p ^ e : ℕ) : ZMod (p ^ e)) • 1
        have hph : (encrypt (p ^ e) (castPoly s_in) a (e_in + e_shift) m).phase
            (castPoly (q := q_in) s_in) = castPoly (q := q_in) w := by
          have hadd : (((p ^ e : ℕ) : ZMod q_in) * ((q_in / p ^ e : ℕ) : ZMod q_in)) +
              ((q_in % p ^ e : ℕ) : ZMod q_in) = 0 := by
            rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_self]
          rw [phase_encrypt, smul_add, ← add_assoc, map_add, castPoly_smul_nat, castPoly_smul_nat,
            smul_smul, eq_neg_of_add_eq_zero_left hadd, neg_smul, map_sub, castPoly_smul_nat,
            sub_eq_add_neg]
        have hm' : castPoly (q := p ^ e) w = m' := by
          rw [map_sub, map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero,
            castPoly_smul_nat, map_one]
        have hw (k : Fin d) :
            |w.coeffs k| ≤ ((p ^ e / 2 + p ^ e * B_in + q_in % p ^ e : ℕ) : ℤ) := by
          have h1' : ∀ k' : Fin d, |(1 : Negacyclic ℤ d).coeffs k'| ≤ (1 : ℕ) := fun k' => by
            rw [Negacyclic.coeffs_one]
            split_ifs <;> simp
          have h2 := abs_natSmul_coeffs_le (t := q_in % p ^ e) h1' k
          rw [mul_one] at h2
          simpa only [w, Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using
            (abs_sub _ _).trans (add_le_add (abs_encrypt_phase_le m he_in k) h2)
        have hdec := bgvBootstrap_decrypt_eq (NeZero.pos q_in) hq₀ hp hmod hcop hQ_len s_in s_out
          hs_in rlk e_rlk hrlk_ok he_rlk bk e_bk hbk_ok he_bk _ w m' hph hm' hw
          (hmargin_of_linf hs_in hmargin) hQ
        have hne : m' ≠ m := fun heq => by
          have h0 : (((q_in % p ^ e : ℕ) : ZMod (p ^ e)) •
              (1 : Negacyclic (ZMod (p ^ e)) d)).coeffs ⟨0, NeZero.pos d⟩ = 0 := by
            rw [sub_eq_self.mp heq, Negacyclic.coeffs_zero, Pi.zero_apply]
          simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_one,
            ↓reduceIte, mul_one] at h0
          exact hdvd (Nat.dvd_iff_mod_eq_zero.mpr ((Nat.mod_mod q_in (p ^ e)).symm.trans
            (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (q_in % p ^ e) (p ^ e)).mp h0))))
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec]
        exact hne).trans (by simp)
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero hle

/-! ### 4. Concrete Non-Degenerate `< 1` and `= 1` Witnesses -/

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun k => if ω k then 1 else -1

private theorem witCoinPolyLaw_tail_zero {B : ℕ} (hB : 1 ≤ B) :
    witCoinPolyLaw.toOuterMeasure {p | ¬ ∀ k : Fin 2, |p.coeffs k| ≤ (B : ℤ)} ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun p hp => ?_).le
  rw [witCoinPolyLaw, PMF.mem_support_map_iff] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  exact not_not.mpr fun k => by
    cases h : ω k <;> simp [h] <;> omega

private theorem witCoprime_Q : Nat.Coprime 2 (2 ^ 3072 - 1) :=
  Nat.coprime_two_left.mpr ⟨2 ^ 3071 - 1, by
    have : 0 < 2 ^ 3071 := pow_pos (by decide) 3071
    rw [show (3072 : ℕ) = 3071 + 1 from rfl, pow_succ']
    omega⟩

private theorem witHQLen : 2 ^ 3072 - 1 ≤ 2 ^ (96 * 32) := by
  rw [show 96 * 32 = 3072 from rfl]
  exact Nat.sub_le _ _

private theorem witness_hQ_ok : 2 * bgvBootstrapNoise 2 2 1 3 32 96 5 3 99 < 2 ^ 3072 - 1 := by
  have h2add {a b : ℕ} (h : a < b) : 2 ^ a + 2 ^ a ≤ 2 ^ b :=
    (show 2 ^ a + 2 ^ a = 2 ^ (a + 1) by rw [pow_succ, mul_two]) ▸
      Nat.pow_le_pow_right (by decide) h
  have hstep : ∀ {T B m a n k kT : ℕ}, T ≤ 16 → T / 2 = 2 ^ kT →
      a + (n - 1) * (m + 1) = k → B < 2 ^ m → m + kT + 1 < a → 46 ≤ m + kT + 1 → m < k →
      (B + bgvHornerNoise 2 T 16 32 96 5 B n) / 2 < 2 ^ k := by
    intro T B m a n k kT hT hkT hidx hB ha h46 hmk
    set C := 16 * 96 * 2 * (2 ^ 32 - 1) * 5 + T / 2
    have hKT : C ≤ 2 ^ 46 :=
      (Nat.add_le_add (by simp : 16 * 96 * 2 * (2 ^ 32 - 1) * 5 ≤ 16 * 96 * 2 * 2 ^ 32 * 5)
        (by omega : T / 2 ≤ 8)).trans (by norm_num)
    have h1 : 2 * B * (T / 2) + C ≤ 2 ^ a := by
      have ha' : 2 * 2 ^ m * 2 ^ kT + 2 ^ 46 ≤ 2 ^ a := by
        rw [show 2 * 2 ^ m * 2 ^ kT = 2 ^ (m + kT + 1) by rw [mul_assoc, ← pow_add, ← pow_succ']]
        exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) h46) _).trans (h2add ha)
      rw [← hkT] at ha'
      exact (Nat.add_le_add (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 2 (Nat.le_of_lt hB))) hKT).trans ha'
    have h2 : 2 * B + 1 ≤ 2 ^ (m + 1) :=
      (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left hB (by decide))).trans (by rw [← pow_succ'])
    have hH := bgvHornerNoise_le_pow (d := 2) (T := T) (T_max := 16) (b := 32) (ksLen := 96)
      (kskBd := 5) (B := B) (a := a) (c := m + 1) h1 h2 n
    exact Nat.div_lt_of_lt_mul (by
      linarith [Nat.add_lt_add_of_lt_of_le
        (hB.trans (Nat.pow_lt_pow_right (show 1 < 2 by decide) hmk)) (hidx ▸ hH)])
  have hB1 : (904 + bgvHornerNoise 2 16 16 32 96 5 904 8) / 2 < 2 ^ 122 := by
    norm_num [bgvHornerNoise]
  have hstep1 := hstep (T := 8) (m := 122) (a := 126) (n := 6) (k := 741) (kT := 2)
    (by decide) (by decide) (by decide) hB1 (by decide) (by decide) (by decide)
  have hstep2 := hstep (T := 4) (m := 741) (a := 744) (n := 4) (k := 2970) (kT := 1)
    (by decide) (by decide) (by decide) hstep1 (by decide) (by decide) (by decide)
  have h113 : 113 ≤ 2 ^ 2970 :=
    (by decide : 113 ≤ 2 ^ 7).trans (pow_le_pow_right₀ (by decide) (by decide : 7 ≤ 2970))
  have hfin : 2 * bgvBootstrapNoise 2 2 1 3 32 96 5 3 99 ≤ 2 ^ 2973 :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2
      (Nat.add_le_add h113 (Nat.le_of_lt hstep2)))).trans_eq
      (by rw [← two_mul, ← mul_assoc, ← mul_assoc, show 2 * 2 * 2 = 2 ^ 3 by decide, ← pow_add])
  have h1 := h2add (a := 2973) (b := 3072) (by decide)
  have h2 : 1 < 2 ^ 2973 :=
    (by decide : 1 < 2 ^ 1).trans_le (pow_le_pow_right₀ (by decide) (by decide : 1 ≤ 2973))
  omega

private theorem witNeZero_Q : NeZero (2 ^ 3072 - 1) := ⟨Nat.ne_zero_of_lt witness_hQ_ok⟩

-- Witness 1 (`< 1` sub-Gaussian self-bootstrapping bound): `d = 2, p = 2, e = 1, r = 3`,
-- `q_in = 1001, q₀ = 99`, odd `Q = 2 ^ 3072 - 1` (`b = 32, ksLen = 96`), non-constant distinct-
-- coefficient plaintext `m = ![0, 1]`, uniform masks, and fair `±1` coin secret/errors (`σ = 1`).
private example :
    let m : Negacyclic (ZMod (2 ^ 1)) 2 := Negacyclic.ofCoeffs ![0, 1]
    let P (Q : ℕ) [NeZero Q] : Prop :=
      m.coeffs 0 ≠ m.coeffs 1 ∧
        (bgvBootstrapDecodeErrorGame 1001 99 Q 2 1 3 32 96
          witCoinPolyLaw PMF.pure witCoinPolyLaw witCoinPolyLaw witCoinPolyLaw m).succProbability <
          1
    @P (2 ^ 3072 - 1) witNeZero_Q := by
  intro m P
  suffices h : ∀ (Q : ℕ) [NeZero Q], 2 * bgvBootstrapNoise 2 2 1 3 32 96 5 3 99 < Q →
      Nat.Coprime 2 Q → Q ≤ 2 ^ (96 * 32) → P Q from
    @h (2 ^ 3072 - 1) witNeZero_Q witness_hQ_ok witCoprime_Q witHQLen
  intro Q _ hQ_ok hcop hQ_len
  refine ⟨by decide, ?_⟩
  have hle := succProbability_bgvBootstrapDecodeErrorGame_le_of_subgaussian
    (q_in := 1001) (q₀ := 99) (Q := Q) (p := 2) (e := 1) (r := 3) (b := 32)
    (ksLen := 96) (B_s := 2) (B_in := 2) (kskBd := 5) (B_bk := 3) Nat.prime_two (by decide)
    hcop hQ_len
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1 PMF.pure
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m (by decide) hQ_ok
  refine hle.trans_lt (NNReal.coe_lt_coe.mp ?_)
  have hexp92 : Real.exp (-(9 / 2 : ℝ)) ≤ 8 / 125 := by
    have h1 : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp (3 / 2 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (3 / 2 : ℝ)]) 3
    rw [← Real.exp_natCast_mul] at h1
    rw [Real.exp_neg]
    have h2 : (125 / 8 : ℝ) ≤ Real.exp (9 / 2 : ℝ) := by
      norm_num at h1 ⊢
      linarith
    exact (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexp8 : Real.exp (-(8 : ℝ)) ≤ 1 / 81 := by
    have h1 : (3 : ℝ) ^ 4 ≤ (Real.exp 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp2 4
    rw [← Real.exp_natCast_mul] at h1
    rw [Real.exp_neg, one_div]
    have h2 : (81 : ℝ) ≤ Real.exp (8 : ℝ) := by
      norm_num at h1 ⊢
      linarith
    exact inv_anti₀ (by norm_num) h2
  have hexp18 : Real.exp (-(18 : ℝ)) ≤ 1 / 19683 := by
    have h1 : (3 : ℝ) ^ 9 ≤ (Real.exp 2) ^ 9 := pow_le_pow_left₀ (by norm_num) hexp2 9
    rw [← Real.exp_natCast_mul] at h1
    rw [Real.exp_neg, one_div]
    have h2 : (19683 : ℝ) ≤ Real.exp (18 : ℝ) := by
      norm_num at h1 ⊢
      linarith
    exact inv_anti₀ (by norm_num) h2
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_one, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  norm_num at hexp92 hexp8 hexp18 ⊢
  linarith

-- Witness 2 (`= 1` wrap-around sharpness with independent key-switching `s_out ← witCoinPolyLaw`):
-- exact probability `1` under input error shift `((1001 / 2 : ℕ) : ℤ) • 1` at the same parameters
-- with non-constant `m = ![1, 1]`, uniform masks, and random `±1` coin secrets and errors.
private example :
    let m : Negacyclic (ZMod (2 ^ 1)) 2 := Negacyclic.ofCoeffs ![1, 1]
    let e_shift : Negacyclic ℤ 2 := ((1001 / 2 ^ 1 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    let P (Q : ℕ) [NeZero Q] : Prop :=
      m ≠ 0 ∧
        (bgvBootstrapDecodeErrorGame 1001 99 Q 2 1 3 32 96
          witCoinPolyLaw (fun _ => witCoinPolyLaw) (witCoinPolyLaw.map (· + e_shift))
          witCoinPolyLaw witCoinPolyLaw m).succProbability = 1
    @P (2 ^ 3072 - 1) witNeZero_Q := by
  intro m e_shift P
  suffices h : ∀ (Q : ℕ) [NeZero Q], 2 * bgvBootstrapNoise 2 2 1 3 32 96 5 3 99 < Q →
      Nat.Coprime 2 Q → Q ≤ 2 ^ (96 * 32) → P Q from
    @h (2 ^ 3072 - 1) witNeZero_Q witness_hQ_ok witCoprime_Q witHQLen
  intro Q _ hQ_ok hcop hQ_len
  refine ⟨by decide,
    succProbability_bgvBootstrapDecodeErrorGame_shift_eq_one
      (q_in := 1001) (q₀ := 99) (Q := Q) (p := 2) (e := 1) (r := 3) (b := 32)
      (ksLen := 96) (B_s := 1) (B_in := 1) (kskBd := 5) (B_bk := 3) Nat.prime_two (by decide)
      hcop hQ_len (by decide) witCoinPolyLaw (fun _ => witCoinPolyLaw) witCoinPolyLaw
      witCoinPolyLaw witCoinPolyLaw m (by decide) hQ_ok
      (witCoinPolyLaw_tail_zero (by decide)) (witCoinPolyLaw_tail_zero (by decide))
      (witCoinPolyLaw_tail_zero (by decide)) (witCoinPolyLaw_tail_zero (by decide))⟩

end Cslib.Crypto.RLWE.BGV
