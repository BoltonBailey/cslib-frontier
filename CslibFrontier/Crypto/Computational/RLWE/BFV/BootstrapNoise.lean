/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Bootstrap
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Game and Sub-Gaussian Bounds for BFV Bootstrapping

Extends `CslibFrontier/Crypto/Computational/RLWE/BFV/Bootstrap.lean` with a key-sampling law, a
probabilistic decoding-error game, generic tail union bounds, sub-Gaussian coefficient tail
specialization, and exact `= 1` MSB-shift sharpness for full-polynomial BFV bootstrapping
(background: [FanVercauteren2012], [Gentry2009], [GentryHaleviSmart2012b], [Hoeffding1963],
[Vershynin2018]):

1. **Key sampling and decoding-error game** (`bfvBootstrapKeyLaw`,
   `bfvBootstrapDecodeErrorGame`): samples the base-`2 ^ P.b` relinearization key via
   `RLWE.kskLaw` and the `d` per-coefficient bootstrapping ciphertexts via `Probability.PMF.pi`
   and `BFV.ciphertextLaw` (with uniform masks and independent integer error laws, conditional on
   the secrets `(s_in, s_out)`), pairs them with a sampled input ciphertext encrypting `m` modulo
   `p ^ e` via `BFV.ciphertextLaw`, runs `bfvBootstrap`, and checks whether
   `BFV.decrypt (p ^ e) (castPoly s_out)` disagrees with `m`.
2. **Generic five-tail union bound and sub-Gaussian specialization**
   (`succProbability_bfvBootstrapDecodeErrorGame_le`,
   `succProbability_bfvBootstrapDecodeErrorGame_le_of_subgaussian`): bounds the failure
   probability by `δ_s_in + δ_s_out + δ_in + P.ksLen * δ_rlk + d * δ_bk` via
   `bfvBootstrap_decrypt_eq` under `p ^ (e + r) ∣ Q`, the modulus-switching margin `hmargin`, and
   `2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q`, and specializes to independent sub-Gaussian
   integer coefficient laws via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
3. **Exact `= 1` MSB-shift sharpness**
   (`succProbability_bfvBootstrapDecodeErrorGame_shift_eq_one`): shifting any bounded input error
   law by `(delta q_in (p ^ e) : ℤ) • (1 : Negacyclic ℤ d)` when `0 < e` and `[NeZero d]` causes
   `bfvBootstrap` to recover `m + 1 ≠ m` on every supported draw (for all `q_in`, including
   `p ^ e ∣ q_in`), forcing failure probability exactly `1`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BFV/Bootstrap.lean` (deterministic
  full-polynomial BFV bootstrapping and worst-case `ℓ_∞` noise bound `bfvBootstrapNoise`),
  `CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean` (leveled BFV circuit failure without
  bootstrapping), and `CslibFrontier/Crypto/Computational/RLWE/BFV/RNSNoise.lean` (pure-RNS BFV
  decoding-error games without bootstrapping).
* Both self-bootstrapping (`secretOutLaw = PMF.pure`, giving `δ_s_out = 0` whenever
  `B_s ≤ P.secretBd`) and key-switching bootstrapping (arbitrary
  `secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d)` with conditional tail `δ_s_out` on
  `P.secretBd`) are covered. Conditional on `(s_in, s_out)`, the masks and integer errors of
  `rlk`, `bk`, and `ct_in` are sampled independently.
* Noise propagation feeds entrywise `ℓ_∞` tails into the deterministic worst-case margin `hmargin`
  (unsatisfiable when `r = 0`, or when `p = 2` and `r = 1`) and `bfvBootstrapNoise` envelope.
* Sub-Gaussian theorems require no positivity side condition on `σ_s, σ_in, σ_rlk, σ_bk : ℝ≥0`:
  at `σ = 0`, Lean's division-by-zero convention yields `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`,
  giving a valid (trivial) upper bound matching `HasSubgaussianMGF`.
* Computational circular-security reductions, variance/central-limit noise propagation, RNS/NTT
  bootstrapping, and packed-slot `CoeffToSlot` / `SlotToCoeff` transforms are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvBootstrapKeyLaw`: joint sampling law of the unscaled base-`2 ^ P.b`
  relinearization key and `d` per-coefficient bootstrapping ciphertexts via `RLWE.kskLaw` and
  `BFV.ciphertextLaw`.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapDecodeErrorGame`: probabilistic decoding-error game running
  `bfvBootstrap` and `BFV.decrypt` on sampled secrets, bootstrapping keys, and input ciphertext.

## Main results

* `Cslib.Crypto.RLWE.BFV.succProbability_bfvBootstrapDecodeErrorGame_le`: five-tail union bound
  `δ_s_in + δ_s_out + δ_in + P.ksLen * δ_rlk + d * δ_bk` on `bfvBootstrapDecodeErrorGame`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvBootstrapDecodeErrorGame_le_of_subgaussian`:
  exponential sub-Gaussian tail specialization for independent coefficient error laws.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvBootstrapDecodeErrorGame_shift_eq_one`: exact `= 1`
  MSB-shift sharpness under input error shift `(delta q_in (p ^ e) : ℤ) • (1 : Negacyclic ℤ d)`.

## References

Background references only.

* [Junfeng Fan and Frederik Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  Cryptology ePrint Archive, Paper 2012/144, 2012][FanVercauteren2012].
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

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability ProbabilityTheory
open scoped NNReal

/-! ### 1. Key-Sampling Law and Decoding-Error Game -/

/-- Joint sampling law of BFV bootstrapping keys `(rlk, bk)` under secrets `(s_in, s_out)` at
modulus `Q`, gadget parameters `P`, and extended plaintext modulus `p ^ (e + r)`: samples an
unscaled base-`2 ^ P.b` relinearization key `rlk` for `castPoly s_out ^ 2 → castPoly s_out` via
`RLWE.kskLaw` with integer errors from `rlkErrLaw`, and independently samples `d` per-coefficient
bootstrapping ciphertexts `bk j` encrypting `(s_in.coeffs j : ZMod (p ^ (e + r))) • 1` via
`BFV.ciphertextLaw` with integer errors from `bkErrLaw`. -/
@[expose] noncomputable def bfvBootstrapKeyLaw {d : ℕ} (Q : ℕ) [NeZero Q]
    (p e r : ℕ) (P : LeveledParams Q) (s_in s_out : Negacyclic ℤ d)
    (rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d)) :
    PMF (KeySwitchKey d Q P.ksLen × (Fin d → Ciphertext d Q)) := do
  let sOut : Negacyclic (ZMod Q) d := castPoly s_out
  let rlk ← kskLaw P.ksLen P.b (rlkErrLaw.map (castPoly (q := Q))) sOut (sOut ^ 2)
  let bk ← Probability.PMF.pi fun j : Fin d =>
    ciphertextLaw (PMF.pure sOut) (bkErrLaw.map (castPoly (q := Q)))
      ((s_in.coeffs j : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))
  return (rlk, bk)

/-- Probabilistic decoding-error game for full-polynomial BFV bootstrapping: samples `s_in` from
`secretInLaw`, `s_out` from `secretOutLaw s_in` (supporting both self-bootstrapping via `PMF.pure`
and key-switching bootstrapping via an independent law), keys `(rlk, bk)` from
`bfvBootstrapKeyLaw`, and a BFV ciphertext `ct_in` encrypting `m` modulo `p ^ e` under
`castPoly s_in` via `BFV.ciphertextLaw` with integer error from `inErrLaw`; runs `bfvBootstrap`
and returns `true` iff `BFV.decrypt (p ^ e) (castPoly s_out)` disagrees with `m`. -/
@[expose] noncomputable def bfvBootstrapDecodeErrorGame {d : ℕ} (q_in Q : ℕ)
    [NeZero q_in] [NeZero Q] (p e r : ℕ) (P : LeveledParams Q)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d) : Game := do
  let s_in ← secretInLaw
  let s_out ← secretOutLaw s_in
  let (rlk, bk) ← bfvBootstrapKeyLaw Q p e r P s_in s_out rlkErrLaw bkErrLaw
  let ct_in ← ciphertextLaw (PMF.pure (castPoly s_in)) (inErrLaw.map (castPoly (q := q_in))) m
  let ct_out := bfvBootstrap p e r P rlk bk ct_in
  return decide (decrypt (p ^ e) (castPoly s_out) ct_out ≠ m)

/-! ### 2. Private Tail, Margin, and Shift Helpers -/

private theorem hmargin_of_linf {d q_in p e r B_s B_in : ℕ} {s_in : Negacyclic ℤ d}
    (hs : ∀ k, |s_in.coeffs k| ≤ (B_s : ℤ))
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (d : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ)) :
    (p ^ (e + r) : ℚ) / q_in * B_in +
      ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
      (1 + ∑ l : Fin d, |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ) := by
  have hsum : ∑ l : Fin d, |(s_in.coeffs l : ℚ)| ≤ (d : ℚ) * B_s :=
    (Finset.sum_le_sum fun l _ => by
      have hl : |(s_in.coeffs l : ℚ)| ≤ (B_s : ℚ) := by exact_mod_cast hs l
      exact hl).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  linarith

private theorem toOuterMeasure_bfvBootstrapGame_bind_le
    {d q_in Q p e r B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q] (P : LeveledParams Q)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d)) (ev : Set Bool)
    (δ_s_in δ_s_out δ_in δ_rlk δ_bk : ℝ≥0)
    (hs_in : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s_in)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ P.kskBd} ≤ δ_rlk)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk)
    (pred : Negacyclic ℤ d → Negacyclic ℤ d → KeySwitchKey d Q P.ksLen →
      (Fin d → Ciphertext d Q) → Negacyclic (ZMod q_in) d → Negacyclic ℤ d → Bool)
    (hgood : ∀ s_in s_out rlk bk a e_in,
      (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (∀ k, |s_out.coeffs k| ≤ (P.secretBd : ℤ)) →
      (∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
        IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk ∧
        ∀ j k, |(e_rlk j).coeffs k| ≤ P.kskBd) →
      (∃ e_bk : Fin d → Negacyclic ℤ d,
        (∀ j, PhaseRel (p ^ (e + r)) (castPoly s_out) (bk j)
          (plainLift ((s_in.coeffs j : ZMod (p ^ (e + r))) •
            (1 : Negacyclic (ZMod (p ^ (e + r))) d))) (e_bk j)) ∧
        ∀ j k, |(e_bk j).coeffs k| ≤ (B_bk : ℤ)) →
      (∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)) →
      pred s_in s_out rlk bk a e_in ∉ ev) :
    (secretInLaw.bind fun s_in =>
      (secretOutLaw s_in).bind fun s_out =>
        (bfvBootstrapKeyLaw Q p e r P s_in s_out rlkErrLaw bkErrLaw).bind fun keys =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q_in) d)).bind fun a =>
            inErrLaw.bind fun e_in =>
              PMF.pure (pred s_in s_out keys.1 keys.2 a e_in)).toOuterMeasure ev ≤
      ((δ_s_in + δ_s_out + δ_in + (P.ksLen : ℝ≥0) * δ_rlk + (d : ℝ≥0) * δ_bk : ℝ≥0) :
        ENNReal) := by
  have hsum :
      ((δ_s_in + δ_s_out + δ_in + (P.ksLen : ℝ≥0) * δ_rlk + (d : ℝ≥0) * δ_bk : ℝ≥0) :
        ENNReal) =
      (δ_s_in : ENNReal) + ((δ_s_out : ENNReal) +
        ((((P.ksLen : ℝ≥0) * δ_rlk : ℝ≥0) : ENNReal) +
          ((((d : ℝ≥0) * δ_bk : ℝ≥0) : ENNReal) + (δ_in : ENNReal)))) := by
    simp only [ENNReal.coe_add]
    ac_rfl
  rw [hsum]
  refine (PMF.toOuterMeasure_bind_le_add secretInLaw _ _ ev _ fun s_in _ hsi => ?_).trans
    (add_le_add hs_in le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add (secretOutLaw s_in) _ _ ev _ fun s_out _ hso => ?_).trans
    (add_le_add (hs_out s_in (not_not.mp hsi)) le_rfl)
  simp only [bfvBootstrapKeyLaw, pmf_norm]
  refine (toOuterMeasure_kskLaw_bind_le rlkErrLaw (castPoly s_out) ((castPoly s_out) ^ 2) hrlk
    ev _ (errRest := (d : ℝ≥0) * δ_bk + δ_in) fun rlk hrlk_ok => ?_).trans_eq
    (by simp only [ENNReal.coe_add])
  simp only [ciphertextLaw_eq_encrypt, pmf_norm, ENNReal.coe_add]
  refine (PMF.toOuterMeasure_bind_le_add _ _ _ ev _ fun bk _ hbk_ok => ?_).trans
    (add_le_add (toOuterMeasure_pi_bind_err_bad_le
      (fun _ => PMF.uniformOfFintype _) bkErrLaw B_bk hbk
      (fun j a e_j => encrypt (p ^ (e + r)) (castPoly s_out) a e_j
        ((s_in.coeffs j : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d)))
      (fun j ct e_j => PhaseRel (p ^ (e + r)) (castPoly s_out) ct
        (plainLift ((s_in.coeffs j : ZMod (p ^ (e + r))) •
          (1 : Negacyclic (ZMod (p ^ (e + r))) d))) e_j)
      fun j a e_j => phase_encrypt (p ^ (e + r)) (castPoly s_out) a e_j _) le_rfl)
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    (PMF.toOuterMeasure_bind_le_add inErrLaw _ _ ev 0 fun e_in _ hin_ok => ?_).trans
      (by simpa only [add_zero] using hin)
  choose e_bk hbk_ph hbk_bd using not_not.mp hbk_ok
  have hnot := hgood s_in s_out rlk bk a e_in (not_not.mp hsi)
    (not_not.mp hso) hrlk_ok ⟨e_bk, hbk_ph, hbk_bd⟩ (not_not.mp hin_ok)
  simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, le_rfl]

/-! ### 3. Five-Tail Union Bound, Sub-Gaussian Specialization, and MSB-Shift Sharpness -/

/-- Five-tail union bound for `bfvBootstrapDecodeErrorGame`: under prime `p`, `p ^ (e + r) ∣ Q`,
the modulus-switching margin `hmargin`, and `2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q`,
the decoding-failure probability is at most
`δ_s_in + δ_s_out + δ_in + P.ksLen * δ_rlk + d * δ_bk`. The bound `hs_out` is conditioned on
`‖s_in‖_∞ ≤ B_s`, so self-bootstrapping (`secretOutLaw = PMF.pure`) gives `δ_s_out = 0` whenever
`B_s ≤ P.secretBd`. -/
theorem succProbability_bfvBootstrapDecodeErrorGame_le
    {d q_in Q p e r B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q] (P : LeveledParams Q)
    (hp : p.Prime) (hdvd : p ^ (e + r) ∣ Q)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (d : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q)
    (δ_s_in δ_s_out δ_in δ_rlk δ_bk : ℝ≥0)
    (hs_in : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s_in)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ P.kskBd} ≤ δ_rlk)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk) :
    (bfvBootstrapDecodeErrorGame q_in Q p e r P secretInLaw secretOutLaw
      inErrLaw rlkErrLaw bkErrLaw m).succProbability ≤
      δ_s_in + δ_s_out + δ_in + (P.ksLen : ℝ≥0) * δ_rlk + (d : ℝ≥0) * δ_bk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simp only [bfvBootstrapDecodeErrorGame, ciphertextLaw_eq_encrypt, pmf_norm]
  refine toOuterMeasure_bfvBootstrapGame_bind_le (p := p) (e := e) (r := r) P
    secretInLaw secretOutLaw inErrLaw rlkErrLaw bkErrLaw {true}
    δ_s_in δ_s_out δ_in δ_rlk δ_bk hs_in hs_out hin hrlk hbk
    (fun s_in s_out rlk bk a e_in =>
      decide (decrypt (p ^ e) (castPoly s_out)
        (bfvBootstrap p e r P rlk bk (encrypt (p ^ e) (castPoly s_in) a e_in m)) ≠ m))
    fun s_in s_out rlk bk a e_in hsi hso ⟨e_rlk, hrlk_ok, he_rlk⟩ ⟨e_bk, hbk_ok, he_bk⟩ he_in => by
      have hdec := bfvBootstrap_decrypt_eq (NeZero.pos q_in) hp hdvd P s_in s_out rlk e_rlk hso
        hrlk_ok he_rlk bk e_bk hbk_ok he_bk (encrypt (p ^ e) (castPoly s_in) a e_in m) m e_in
        (phase_encrypt (p ^ e) (castPoly s_in) a e_in m) he_in (hmargin_of_linf hsi hmargin) hQ
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not, hdec]

/-- Sub-Gaussian tail specialization for `bfvBootstrapDecodeErrorGame`: when `s_in`, `e_in`, and
each entry of `rlk` and `bk` draw `d` independent sub-Gaussian integer coefficients with variance
proxies `σ_s ^ 2, σ_in ^ 2, σ_rlk ^ 2, σ_bk ^ 2`, failure probability is at most `δ_s_out` plus the
weighted sum of the four exponential coefficient tails. -/
theorem succProbability_bfvBootstrapDecodeErrorGame_le_of_subgaussian
    {d q_in Q p e r B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q] (P : LeveledParams Q)
    {Ω_s Ω_in Ω_rlk Ω_bk : Type*}
    [Finite Ω_s] [Finite Ω_in] [Finite Ω_rlk] [Finite Ω_bk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    (hp : p.Prime) (hdvd : p ^ (e + r) ∣ Q)
    (μ_s : Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d)) (δ_s_out : ℝ≥0)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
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
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (d : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q) :
    (bfvBootstrapDecodeErrorGame q_in Q p e r P
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun k => val_s (ω k))
      secretOutLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun k => val_in (ω k))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun k => val_rlk (ω k))
      ((Probability.PMF.pi μ_bk).map fun ω => Negacyclic.ofCoeffs fun k => val_bk (ω k))
      m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
      δ_s_out +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
      (P.ksLen : ℝ≥0) * Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
      (d : ℝ≥0) * Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_bk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) :=
  succProbability_bfvBootstrapDecodeErrorGame_le P hp hdvd _ secretOutLaw _ _ _ m hmargin hQ
    _ δ_s_out _ _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s hsub_s)
    hs_out
    (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in hsub_in)
    (toOuterMeasure_polyOfCoeffLaw_le μ_rlk val_rlk σ_rlk P.kskBd hsub_rlk)
    (toOuterMeasure_polyOfCoeffLaw_le μ_bk val_bk σ_bk B_bk hsub_bk)

/-- Exact `= 1` MSB-shift sharpness for `bfvBootstrapDecodeErrorGame`: for every `0 < e` and
`[NeZero d]` (with no divisibility constraint between `p ^ e` and `q_in`), shifting any bounded
input error law by `(delta q_in (p ^ e) : ℤ) • (1 : Negacyclic ℤ d)` causes `bfvBootstrap` to
recover `m + 1 ≠ m` on every supported draw, forcing failure probability `1`. -/
theorem succProbability_bfvBootstrapDecodeErrorGame_shift_eq_one
    {d q_in Q p e r B_s B_in B_bk : ℕ} [NeZero d] [NeZero q_in] [NeZero Q] (P : LeveledParams Q)
    (hp : p.Prime) (he : 0 < e) (hdvd : p ^ (e + r) ∣ Q)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * ((B_in + q_in % p ^ e : ℕ) : ℚ) +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (d : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q)
    (hs_in : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ 0)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ P.kskBd} ≤ 0)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := (delta q_in (p ^ e) : ℤ) • (1 : Negacyclic ℤ d)
    (bfvBootstrapDecodeErrorGame q_in Q p e r P secretInLaw secretOutLaw
      (inErrLaw.map (· + e_shift)) rlkErrLaw bkErrLaw m).succProbability = 1 := by
  intro e_shift
  have ht : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
  have : Fact (1 < p ^ e) := ⟨ht⟩
  have hle : (bfvBootstrapDecodeErrorGame q_in Q p e r P secretInLaw secretOutLaw
      (inErrLaw.map (· + e_shift)) rlkErrLaw bkErrLaw m).toOuterMeasure {false} ≤ 0 := by
    simp only [bfvBootstrapDecodeErrorGame, ciphertextLaw_eq_encrypt]
    simp only [pmf_norm]
    refine (toOuterMeasure_bfvBootstrapGame_bind_le (p := p) (e := e) (r := r) P
      secretInLaw secretOutLaw inErrLaw rlkErrLaw bkErrLaw {false}
      0 0 0 0 0 hs_in hs_out hin hrlk hbk
      (fun s_in s_out rlk bk a e_in =>
        decide (decrypt (p ^ e) (castPoly s_out)
          (bfvBootstrap p e r P rlk bk (encrypt (p ^ e) (castPoly s_in) a (e_in + e_shift) m)) ≠
          m))
      fun s_in s_out rlk bk a e_in hsi hso ⟨e_rlk, hrlk_ok, he_rlk⟩ ⟨e_bk, hbk_ok, he_bk⟩
          he_in => by
        have : NeZero (p ^ e) := ⟨by omega⟩
        obtain ⟨hph, hbd⟩ := phase_encrypt_add_shift (castPoly s_in) a e_in he_in m 1
        rw [plainLift_one ht] at hph
        have hdec := bfvBootstrap_decrypt_eq (NeZero.pos q_in) hp hdvd P s_in s_out rlk e_rlk hso
          hrlk_ok he_rlk bk e_bk hbk_ok he_bk _ (m + 1) _ hph hbd (hmargin_of_linf hsi hmargin) hQ
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
        dsimp only [e_shift]
        rw [hdec]
        exact ne_self_add_one ht m).trans (by simp)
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

-- Witness 1 (`< 1` sub-Gaussian self-bootstrapping bound): `d = 2`, `p = 2, e = 4, r = 3`
-- (`p ^ e = 16`, `p ^ r = 8`, `e > r ≥ 1`, `128 ∣ 2 ^ 1024`), `q_in = 10001` (`q_in % 16 = 1`),
-- `Q = 2 ^ 1024` (`b = 16, ksLen = 64, kskBd = 6, secretBd = 2`), distinct nonzero plaintext
-- `m = ![3, 7]`, uniform masks, and fair `±1` coin secret/errors (`σ = 1`).
private example :
    let P : LeveledParams (2 ^ 1024) := ⟨16, 64, 6, 2, by rw [show 64 * 16 = 1024 from rfl]⟩
    let m : Negacyclic (ZMod (2 ^ 4)) 2 := Negacyclic.ofCoeffs ![3, 7]
    m.coeffs 0 ≠ m.coeffs 1 ∧ m.coeffs 0 ≠ 0 ∧ m.coeffs 1 ≠ 0 ∧
      (bfvBootstrapDecodeErrorGame 10001 (2 ^ 1024) 2 4 3 P
        witCoinPolyLaw PMF.pure witCoinPolyLaw witCoinPolyLaw witCoinPolyLaw m).succProbability <
        1 := by
  intro P m
  have hQ_ok : 2 * 2 ^ 4 * bfvBootstrapNoise 2 (2 ^ 1024) 2 4 3 3 P < 2 ^ 1024 := by decide +kernel
  have hdvd : 2 ^ (4 + 3) ∣ 2 ^ 1024 := ⟨2 ^ 1017, by rw [← pow_add]⟩
  have hle := succProbability_bfvBootstrapDecodeErrorGame_le_of_subgaussian
    (q_in := 10001) (Q := 2 ^ 1024) (p := 2) (e := 4) (r := 3) (B_s := 2) (B_in := 2) (B_bk := 3)
    P Nat.prime_two hdvd
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1 PMF.pure 0
    (fun s_in hs => by
      have hnot : s_in ∉ {s : Negacyclic ℤ 2 | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} :=
        not_not.mpr fun k => hs k
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot]
      exact le_rfl)
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    m (by norm_num) hQ_ok
  refine ⟨by decide, by decide, by decide, hle.trans_lt (NNReal.coe_lt_coe.mp ?_)⟩
  have hexp_le : ∀ {a x : ℝ} (n : ℕ), 0 ≤ a → (n : ℝ) * a ≤ x →
      Real.exp (-x) ≤ (a + 1)⁻¹ ^ n := fun {a x} n ha hax => by
    have h1 : (a + 1) ^ n ≤ Real.exp ((n : ℝ) * a) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp a) n
    rw [Real.exp_neg, inv_pow]
    exact inv_anti₀ (by positivity) (h1.trans (Real.exp_le_exp.mpr hax))
  have hexp92 : Real.exp (-(9 / 2 : ℝ)) ≤ 8 / 125 :=
    (hexp_le 3 (a := 3 / 2) (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have hexp8 : Real.exp (-(8 : ℝ)) ≤ 1 / 81 :=
    (hexp_le 4 (a := 2) (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have hexp492 : Real.exp (-(49 / 2 : ℝ)) ≤ 1 / 531441 :=
    (hexp_le 12 (a := 2) (by norm_num) (by norm_num)).trans_eq (by norm_num)
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_mul, NNReal.coe_zero, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  change (2 : ℝ) * (2 * Real.exp (-((2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) + 0 +
      (2 : ℝ) * (2 * Real.exp (-((2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
      (64 : ℝ) * ((2 : ℝ) * (2 * Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) +
      (2 : ℝ) * ((2 : ℝ) * (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) < 1
  norm_num at hexp92 hexp8 hexp492 ⊢
  linarith

-- Witness 2 (`= 1` MSB-shift sharpness with independent key-switching `s_out ← witCoinPolyLaw`):
-- exact probability `1` under input error shift `(delta 10001 16 : ℤ) • 1` at the same parameters
-- with distinct nonzero `m = ![5, 9]`, uniform masks, and random `±1` coin secrets and errors.
private example :
    let P : LeveledParams (2 ^ 1024) := ⟨16, 64, 6, 2, by rw [show 64 * 16 = 1024 from rfl]⟩
    let m : Negacyclic (ZMod (2 ^ 4)) 2 := Negacyclic.ofCoeffs ![5, 9]
    let e_shift : Negacyclic ℤ 2 := (delta 10001 (2 ^ 4) : ℤ) • (1 : Negacyclic ℤ 2)
    m.coeffs 0 ≠ m.coeffs 1 ∧ m.coeffs 0 ≠ 0 ∧ m.coeffs 1 ≠ 0 ∧
      (bfvBootstrapDecodeErrorGame 10001 (2 ^ 1024) 2 4 3 P
        witCoinPolyLaw (fun _ => witCoinPolyLaw) (witCoinPolyLaw.map (· + e_shift))
        witCoinPolyLaw witCoinPolyLaw m).succProbability = 1 := by
  intro P m e_shift
  exact ⟨by decide, by decide, by decide,
    succProbability_bfvBootstrapDecodeErrorGame_shift_eq_one
      (q_in := 10001) (Q := 2 ^ 1024) (p := 2) (e := 4) (r := 3) (B_s := 1) (B_in := 1) (B_bk := 3)
      P Nat.prime_two (by decide) ⟨2 ^ 1017, by rw [← pow_add]⟩
      witCoinPolyLaw (fun _ => witCoinPolyLaw) witCoinPolyLaw witCoinPolyLaw witCoinPolyLaw m
      (by norm_num) (by decide +kernel)
      (witCoinPolyLaw_tail_zero (by decide))
      (fun _ _ => witCoinPolyLaw_tail_zero (by decide))
      (witCoinPolyLaw_tail_zero (by decide))
      (witCoinPolyLaw_tail_zero (by decide))
      (witCoinPolyLaw_tail_zero (by decide))⟩

end Cslib.Crypto.RLWE.BFV
