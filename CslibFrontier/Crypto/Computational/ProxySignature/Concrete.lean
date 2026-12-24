/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Computational.ProxySignature.Security
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete ROM Forking Bounds, Finite-Control Steps, and Refutations for Proxy Signatures

Concrete quantitative security bounds, finite-control intermediate steps and asymptotic recovery,
and unconditional attack witnesses for
`Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyWarrantNativeROMScheme`
and `wordProxyProtectionGame` (`CslibFrontier/Crypto/Computational/ProxySignature/Scheme.lean` and
`Security.lean`).

Following `CslibFrontier/Crypto/Computational/SchnorrSignature/Concrete.lean` and
`CslibFrontier/Crypto/Computational/DiscreteLog/Concrete.lean`, finite-control resource tracking
(`#5285`) bounds both tape count and finite-control cardinality alongside step count so lookup-table
cheating in `(k, |Control|)` is excluded:

* `proxyConcreteError` and `proxyConcreteError_lt_one`: explicit two-order forking error surface
  and a non-trivial parameter regime certifying `proxyConcreteError clock qOrd n m wDL < 1`.
* `proxyConcreteForkingAdversary` and `isPPTOn_proxyConcreteForkingAdversary`: concrete
  two-order forking discrete-logarithm extractor and its uniform PPT certificate.
* `succProbability_wordProxyWarrantEufCmaGame_le_of_runOracle`: concrete fixed-parameter
  `(machine, clock, keysLen)` ROM warrant-EUF-CMA reduction against
  `proxyConcreteForkingAdversary`.
* `exists_wordProxyWarrantEufCmaGame_le_of_controlWithin`: existential post-adversary
  `ControlProfile` intermediate step (a step only, not a concrete `(t, q) ↦ B'` finite-control
  transfer; explicit oracle-machine control-overhead maps remain open under `#4088` and `#5285`).
  Unpacks any uniform strict oracle-PPT word forger into post-adversary existential witnesses
  `(c, e, keyC, keyD)` and a polynomially bounded `ControlProfile` `B'` (hoisted ahead of `εDL`),
  bounding `wordProxyWarrantEufCmaGame` via `WithinDiscreteLogControl`.
* `warrantEufCma_proxyNativeROMScheme_of_controlWithin`: asymptotic recovery of
  `ProxyWarrantEUFCMA` from finite-control `WithinDiscreteLogControl` bounds via
  `PrimeOrderGroupFamily.discreteLog_of_controlWithin`.
* `isQueryBounded_originalSignerCancellationForger` and
  `succProbability_originalSignerCancellation_eq_one`: unconditional `≤ 2`-RO-query (`0`
  delegation query), probability-`1` concrete refutation of proxy protection for the unweighted
  two-Schnorr variant.
* `zeroChallengeWarrantForger`,
  `inv_two_pow_le_succProbability_wordProxyWarrantEufCmaGame_zeroChallenge`,
  and `not_proxyWarrantEUFCMA_of_not_negligible`: explicit `0`-query strict-PPT forger achieving
  success probability at least `1 / 2 ^ m` (`= 1` at `m = 0`), proving that negligible challenge
  width `1 / 2 ^ width n` is necessary for `ProxyWarrantEUFCMA`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyConcreteError`: concrete two-order ROM
  forking error term.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyConcreteForkingAdversary`: concrete
  `(clock, keysLen)` discrete-logarithm extractor.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.zeroChallengeWarrantForger`: `0`-query `1 / 2 ^ m`
  challenge-collision warrant forger.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyConcreteError_lt_one`
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_proxyConcreteForkingAdversary`
* `DecodablePrimeOrderGroupFamily.succProbability_wordProxyWarrantEufCmaGame_le_of_runOracle`
* `DecodablePrimeOrderGroupFamily.exists_wordProxyWarrantEufCmaGame_le_of_controlWithin`
* `DecodablePrimeOrderGroupFamily.warrantEufCma_proxyNativeROMScheme_of_controlWithin`
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isQueryBounded_originalSignerCancellationForger`
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_proxyWarrantEUFCMA_of_not_negligible`

## References

* [D. Pointcheval, J. Stern,
  *Security Arguments for Digital Signatures and Blind Signatures*][PointchevalStern2000]
* [M. Bellare, G. Neven,
  *Multi-Signatures in the Plain Public-Key Model and a General Forking Lemma*][BellareNeven2006]
* [C. P. Schnorr, *Efficient Signature Generation by Smart Cards*][Schnorr1991]
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.ProxySignature
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

section ConcreteError

/-- Concrete two-order forking ROM EUF-CMA error bound for `proxyWarrantNativeROMScheme` at
private-coin/step clock `clock`, group order `qOrd`, scalar-sampling parameter `n`, challenge width
`m`, and discrete-logarithm advantage `wDL`. -/
@[expose] noncomputable def proxyConcreteError (clock qOrd n m : ℕ) (wDL : ℝ≥0) : ℝ≥0 :=
  let Q : ℕ := clock + 2
  ((clock * (2 * clock) : ℕ) : ℝ≥0) / (qOrd : ℝ≥0) +
    ((3 * clock + 2 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) +
    (Q : ℝ≥0) / (2 ^ m : ℝ≥0) +
    2 * (Q : ℝ≥0) ^ 2 / (2 ^ m : ℝ≥0) +
    (Q : ℝ≥0) * NNReal.sqrt (6 * (wDL + 1 / (2 ^ n : ℝ≥0))) +
    NNReal.sqrt ((Q : ℝ≥0) ^ 3 / (2 ^ m : ℝ≥0) +
      (Q : ℝ≥0) ^ 2 * NNReal.sqrt (6 * (Q : ℝ≥0) ^ 2 * (wDL + 1 / (2 ^ n : ℝ≥0))))

private theorem coe_proxyConcreteError (clock qOrd n m : ℕ) (wDL : ℝ≥0) :
    (proxyConcreteError clock qOrd n m wDL : ℝ) =
      ((clock * (2 * clock) : ℕ) : ℝ) / qOrd +
        ((3 * clock + 2 : ℕ) : ℝ) / 2 ^ n +
        ((clock + 2 : ℕ) : ℝ) / 2 ^ m +
        2 * ((clock + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m +
        ((clock + 2 : ℕ) : ℝ) * √(6 * ((wDL : ℝ) + 1 / 2 ^ n)) +
        √(((clock + 2 : ℕ) : ℝ) ^ 3 / 2 ^ m +
          ((clock + 2 : ℕ) : ℝ) ^ 2 *
            √(6 * ((clock + 2 : ℕ) : ℝ) ^ 2 * ((wDL : ℝ) + 1 / 2 ^ n))) := by
  simp only [proxyConcreteError, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_one, Real.coe_sqrt]

private theorem sqrt_mul_inv_lt {Q x : ℝ} (hQ : 0 ≤ Q) (hx : 0 ≤ x)
    (h : 6 * Q ^ 2 * x < 1 / 324) :
    Q * √(6 * x) < 1 / 18 := by
  have hsq : Q * √(6 * x) = √(6 * Q ^ 2 * x) := by
    calc Q * √(6 * x) = √(Q ^ 2) * √(6 * x) := by rw [Real.sqrt_sq hQ]
      _ = √(Q ^ 2 * (6 * x)) := by rw [← Real.sqrt_mul (sq_nonneg Q)]
      _ = √(6 * Q ^ 2 * x) := by ring_nf
  rw [hsq]
  calc √(6 * Q ^ 2 * x) < √(1 / 324) := Real.sqrt_lt_sqrt (by positivity) h
    _ = 1 / 18 := by rw [show (1 / 324 : ℝ) = (1 / 18) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem proxyConcreteError_m_bounds (clock m : ℕ) (hm : 18 * (clock + 2) ^ 3 < 2 ^ m) :
    let Q : ℝ := ((clock + 2 : ℕ) : ℝ)
    Q / 2 ^ m + 2 * Q ^ 2 / 2 ^ m < 1 / 6 ∧ Q ^ 3 / 2 ^ m < 1 / 18 := by
  intro Q
  have hc2 : 2 ≤ clock + 2 := by omega
  constructor
  · have hsum : Q / 2 ^ m + 2 * Q ^ 2 / 2 ^ m =
        (((clock + 2) + 2 * (clock + 2) ^ 2 : ℕ) : ℝ) / 2 ^ m := by
      simp only [Q]
      push_cast
      ring
    have hm' : ((clock + 2) + 2 * (clock + 2) ^ 2) * 6 < 2 ^ m :=
      lt_of_le_of_lt (by nlinarith) hm
    rw [hsum, div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by simpa using hm')
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hreal : ((18 * (clock + 2) ^ 3 : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hm
    dsimp only [Q]
    cast_linarith [hreal]

private theorem proxyConcreteError_w_bounds (clock n : ℕ) (wDL : ℝ≥0)
    (hw : (wDL : ℝ) + 1 / (2 ^ n : ℝ) < 1 / (1944 * ((clock + 2 : ℕ) : ℝ) ^ 6)) :
    let Q : ℝ := ((clock + 2 : ℕ) : ℝ)
    ((3 * clock + 2 : ℕ) : ℝ) / 2 ^ n < 1 / 6 ∧
      Q * √(6 * ((wDL : ℝ) + 1 / 2 ^ n)) < 1 / 18 ∧
      Q ^ 2 * √(6 * Q ^ 2 * ((wDL : ℝ) + 1 / 2 ^ n)) < 1 / 18 := by
  intro Q
  have hQ2 : (2 : ℝ) ≤ Q := by
    simp only [Q]
    exact_mod_cast (by omega : 2 ≤ clock + 2)
  have hQpos : (0 : ℝ) < Q := by linarith
  have hQ6 : 6 * Q ^ 6 * ((wDL : ℝ) + 1 / 2 ^ n) < 1 / 324 := by
    calc 6 * Q ^ 6 * ((wDL : ℝ) + 1 / 2 ^ n)
        < 6 * Q ^ 6 * (1 / (1944 * Q ^ 6)) := mul_lt_mul_of_pos_left hw (by positivity)
      _ = 1 / 324 := by
          field_simp
          ring
  refine ⟨?_, ?_, ?_⟩
  · have hQ5 : (1 : ℝ) ≤ Q ^ 5 := one_le_pow₀ (by linarith)
    have h3Q : ((3 * clock + 2 : ℕ) : ℝ) ≤ 3 * Q := by dsimp only [Q]; cast_linarith
    have hnum : ((3 * clock + 2 : ℕ) : ℝ) ≤ 6 * Q ^ 6 := by nlinarith
    have hinv : (1 : ℝ) / 2 ^ n ≤ (wDL : ℝ) + 1 / 2 ^ n := le_add_of_nonneg_left wDL.coe_nonneg
    have hmul : ((3 * clock + 2 : ℕ) : ℝ) * (1 / 2 ^ n) < 1 / 324 :=
      lt_of_le_of_lt (mul_le_mul hnum hinv (by positivity) (by positivity)) hQ6
    linarith [show ((3 * clock + 2 : ℕ) : ℝ) / 2 ^ n = _ from div_eq_mul_one_div _ _]
  · have hQ4 : (1 : ℝ) ≤ Q ^ 4 := one_le_pow₀ (by linarith)
    have hpow : Q ^ 2 ≤ Q ^ 6 := by nlinarith [sq_nonneg Q]
    have hQ2_le : 6 * Q ^ 2 * ((wDL : ℝ) + 1 / 2 ^ n) < 1 / 324 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)) hQ6
    exact sqrt_mul_inv_lt hQpos.le (by positivity) hQ2_le
  · rw [mul_assoc 6 (Q ^ 2)]
    refine sqrt_mul_inv_lt (sq_nonneg Q) (by positivity) ?_
    calc 6 * (Q ^ 2) ^ 2 * (Q ^ 2 * ((wDL : ℝ) + 1 / 2 ^ n))
        = 6 * Q ^ 6 * ((wDL : ℝ) + 1 / 2 ^ n) := by ring
      _ < 1 / 324 := hQ6

/-- **Non-trivial concrete security regime**: whenever the group order, challenge width `m`, and
discrete-logarithm advantage `wDL` satisfy explicit polynomial margins relative to `clock`,
`proxyConcreteError clock qOrd n m wDL < 1`. -/
theorem proxyConcreteError_lt_one (clock qOrd n m : ℕ) (wDL : ℝ≥0)
    (hord : 12 * clock ^ 2 < qOrd)
    (hm : 18 * (clock + 2) ^ 3 < 2 ^ m)
    (hw : (wDL : ℝ) + 1 / (2 ^ n : ℝ) < 1 / (1944 * ((clock + 2 : ℕ) : ℝ) ^ 6)) :
    proxyConcreteError clock qOrd n m wDL < 1 := by
  rw [← NNReal.coe_lt_coe, coe_proxyConcreteError, NNReal.coe_one]
  set Q : ℝ := ((clock + 2 : ℕ) : ℝ)
  have hqpos : (0 : ℝ) < qOrd := by exact_mod_cast (by omega : 0 < qOrd)
  have ht1 : ((clock * (2 * clock) : ℕ) : ℝ) / qOrd < 1 / 6 := by
    rw [div_lt_div_iff₀ hqpos (by norm_num)]
    exact_mod_cast (by nlinarith : (clock * (2 * clock)) * 6 < 1 * qOrd)
  obtain ⟨ht34, ht6_sub1⟩ := proxyConcreteError_m_bounds clock m hm
  obtain ⟨ht2, ht5, ht6_sub2⟩ := proxyConcreteError_w_bounds clock n wDL hw
  have ht6 : √(Q ^ 3 / 2 ^ m + Q ^ 2 * √(6 * Q ^ 2 * ((wDL : ℝ) + 1 / 2 ^ n))) < 1 / 3 := by
    calc √(Q ^ 3 / 2 ^ m + Q ^ 2 * √(6 * Q ^ 2 * ((wDL : ℝ) + 1 / 2 ^ n)))
        < √(1 / 9) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = 1 / 3 := by rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Monotonicity of `proxyConcreteError` in the discrete-logarithm advantage `wDL`. -/
theorem proxyConcreteError_mono (clock qOrd n m : ℕ) {w₁ w₂ : ℝ≥0} (hw : w₁ ≤ w₂) :
    proxyConcreteError clock qOrd n m w₁ ≤ proxyConcreteError clock qOrd n m w₂ := by
  rw [← NNReal.coe_le_coe, coe_proxyConcreteError, coe_proxyConcreteError]
  gcongr

end ConcreteError

section ConcreteReduction

variable (F : DecodablePrimeOrderGroupFamily)

/-- Concrete `(clock, keysLen)` discrete-logarithm forking extractor obtained by instantiating
`proxyForkingAdversary` with constant coin/step budget `clock` and public-key length guard
`keysLen`. -/
@[expose] noncomputable def proxyConcreteForkingAdversary {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ) (clock keysLen : ℕ)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.proxyForkingAdversary machine clock 0 keysLen 0 width n input

/-- `proxyConcreteForkingAdversary` is uniform strict PPT for every `(clock, keysLen)`. -/
@[program_certificate]
theorem isPPTOn_proxyConcreteForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) (clock keysLen : ℕ) :
    IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
      (fun input => F.proxyConcreteForkingAdversary machine width clock keysLen input.1 input.2) :=
  F.isPPTOn_proxyForkingAdversary machine clock 0 keysLen 0 width hwidth

/-- **Concrete fixed-parameter ROM warrant-EUF-CMA reduction** for any native word forger realized
on keys of length at most `keysLen` by `machine.runOracle clock`. -/
theorem succProbability_wordProxyWarrantEufCmaGame_le_of_runOracle
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (n clock keysLen : ℕ) (hn : 2 ^ width n ≤ F.order (description n))
    (hkeys : ∀ keys ∈ (ProbComp.eval (F.proxyWarrantNativeKeyGen n (description n))).support,
      keys.1.length ≤ keysLen)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hadv : ∀ keysWord : List Bool, keysWord.length ≤ keysLen →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv keysWord) s =
          ProbOracleComp.runWith oracle
            (machine.runOracle clock (encProd encUnary encBits (n, keysWord))) s) :
    Game.succProbability (wordProxyWarrantEufCmaGame (encBitString (width n))
      (F.proxyWarrantNativeROMScheme n (description n) (width n)) adv) ≤
      proxyConcreteError clock (F.order (description n)) n (width n)
        (Game.succProbability (F.discreteLogGame (fun j => PMF.pure (description j))
          (F.proxyConcreteForkingAdversary machine width clock keysLen) n)) := by
  have hbudget : savedCoinBudget clock 0 keysLen 0 n = clock := by simp [savedCoinBudget]
  have hclose := F.closeTo_wordProxyWarrantEufCmaGame_of_savedWordReplay (description n) n
    (width n) machine clock 0 keysLen 0 adv fun keys hmem Store h s => by
      have hlen : keys.1.length ≤ keysLen := hkeys keys hmem
      rw [hadv keys.1 hlen Store h s, machine.runOracle_eq_bind_runCoins, hbudget]
      refine PMF.bind_congr_on_support _ _ _ fun coins hcoins => ?_
      have hcl : coins.length = clock := BitString.length_of_mem_support_uniformList hcoins
      have htake : coins.take (clock * ((encProd encUnary encBits (n, keys.1)).length + 1) ^ 0) =
          coins := by
        simpa only [pow_zero, mul_one] using List.take_of_length_le hcl.le
      have hkl : keys.1.length ≤ keysLen * (n + 1) ^ 0 := by simpa only [pow_zero, mul_one]
      simp only [savedRawWordReplay, ite_eq_left hkl, htake]
  have hbound := F.succProbability_wordProxyWarrantEufCmaGame_of_closeTo description width
    machine clock 0 keysLen 0 n hn adv hclose
  dsimp only at hbound
  rw [hbudget] at hbound
  rw [← NNReal.coe_le_coe, coe_proxyConcreteError]
  push_cast at hbound ⊢
  exact hbound

end ConcreteReduction

section FiniteControl

variable (F : DecodablePrimeOrderGroupFamily)

/-- **Existential post-adversary `ControlProfile` intermediate step for
`wordProxyWarrantEufCmaGame`:** an intermediate step only, not a concrete `(t, q) ↦ B'`
finite-control transfer (explicit oracle-machine control-overhead maps remain open under `#4088`
and `#5285`). For every polynomial-length deterministic group schedule `description`,
polynomial-time challenge width `width`, and uniform strict oracle-PPT word forger `forger`,
unpacking `forger` produces post-adversary existential witnesses `(c, e, keyC, keyD)` and a
polynomially bounded `ControlProfile` `B'` (depending on `(F, description, width, forger)`,
independent of `εDL` and hoisted ahead of `Game.SuccWithin`) such that every
`WithinDiscreteLogControl` discrete-logarithm bound `εDL` bounds `wordProxyWarrantEufCmaGame` at
every `n` with `2 ^ width n ≤ F.order (description n)` by
`proxyConcreteError (savedCoinBudget c e keyC keyD n) (F.order (description n)) n (width n)`
applied to `εDL n B'`.
Because `(c, e, keyC, keyD)` are existential witnesses chosen after `forger`, this step imposes no
concrete bound at any fixed `n` without a caller-supplied clock (compare
`succProbability_wordProxyWarrantEufCmaGame_le_of_runOracle` for a fixed-clock bound and
`warrantEufCma_proxyNativeROMScheme_of_controlWithin` for asymptotic recovery). Randomized setups
are out of scope. -/
theorem exists_wordProxyWarrantEufCmaGame_le_of_controlWithin
    {description : ℕ → F.Desc}
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    {forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    ∃ (c e keyC keyD : ℕ) (B' : ControlProfile),
      PolynomiallyBounded B'.profile ∧
      ∀ {εDL : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (F.discreteLogGame fun j => PMF.pure (description j))
          (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL →
        ∀ n, 2 ^ width n ≤ F.order (description n) →
          Game.succProbability (wordProxyWarrantEufCmaGame (encBitString (width n))
            (F.proxyWarrantNativeROMScheme n (description n) (width n)) (forger n)) ≤
            proxyConcreteError (savedCoinBudget c e keyC keyD n)
              (F.order (description n)) n (width n) (εDL n B') := by
  obtain ⟨k, Control, hfin, machine, c, e, keyC, keyD, hbound⟩ :=
    F.succProbability_wordProxyWarrantEufCmaGame_le description hdescription width hforger
  obtain ⟨B', hB'poly, hB'⟩ := exists_withinControlProfile_of_isPPTOn
    (F.isPPTOn_proxyForkingAdversary machine c e keyC keyD width hwidth)
  refine ⟨c, e, keyC, keyD, B', hB'poly, fun {εDL} hdlog n hn => ?_⟩
  have hle : Game.succProbability (wordProxyWarrantEufCmaGame (encBitString (width n))
      (F.proxyWarrantNativeROMScheme n (description n) (width n)) (forger n)) ≤
      proxyConcreteError (savedCoinBudget c e keyC keyD n) (F.order (description n)) n
        (width n) (Game.succProbability (F.discreteLogGame (fun k => PMF.pure (description k))
          (F.proxyForkingAdversary machine c e keyC keyD width) n)) := by
    have hle0 := hbound n hn
    dsimp only at hle0
    rw [← NNReal.coe_le_coe, coe_proxyConcreteError]
    push_cast at hle0 ⊢
    exact hle0
  exact hle.trans (proxyConcreteError_mono _ _ _ _ (hdlog n B' _ (hB' n)))

/-- **Asymptotic EUF-CMA recovery from finite-control `WithinDiscreteLogControl` bounds:**
if `F.discreteLogGame` on the deterministic setup `PMF.pure (description n)` obeys a concrete
`Game.SuccWithin` bound `εDL` that is negligible along every polynomially bounded `ControlProfile`,
then `proxyWarrantNativeROMScheme` satisfies `ProxyWarrantEUFCMA`. Randomized setups are out of
scope. -/
theorem warrantEufCma_proxyNativeROMScheme_of_controlWithin
    {description : ℕ → F.Desc}
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame fun j => PMF.pure (description j))
      (PrimeOrderGroupFamily.WithinDiscreteLogControl F.toPrimeOrderGroupFamily) εDL)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εDL n B) :
    F.ProxyWarrantEUFCMA description width :=
  (F.toPrimeOrderGroupFamily.discreteLog_of_controlWithin
    hdlog hneg).warrantEufCma_proxyNativeROMScheme hdescription hwidth hwq hchallenge

-- Boundary witness for why `exists_wordProxyWarrantEufCmaGame_le_of_controlWithin` is an
-- intermediate step rather than a concrete finite-`n` transfer: inflating an unconstrained
-- existential constant `c := 2 ^ N₀` forces `1 < proxyConcreteError` for every `n ≤ N₀`.
private example (N₀ n qOrd m : ℕ) (hn : n ≤ N₀) (wDL : ℝ≥0) :
    1 < proxyConcreteError (savedCoinBudget (2 ^ N₀) 0 0 0 n) qOrd n m wDL := by
  have hbud : savedCoinBudget (2 ^ N₀) 0 0 0 n = 2 ^ N₀ := by simp [savedCoinBudget]
  have hpow : (2 ^ n : ℝ≥0) ≤ 2 ^ N₀ := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  have hterm : (1 : ℝ≥0) < ((3 * 2 ^ N₀ + 2 : ℕ) : ℝ≥0) / 2 ^ n := by
    rw [one_lt_div (by positivity)]
    exact lt_of_le_of_lt hpow (by exact_mod_cast (by omega : 2 ^ N₀ < 3 * 2 ^ N₀ + 2))
  rw [hbud, proxyConcreteError]
  exact hterm.trans_le (le_trans (le_add_of_nonneg_left zero_le)
    (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add le_self_add))))

end FiniteControl

section Refutations

variable (F : DecodablePrimeOrderGroupFamily)

/-- Explicit query bound: the rogue-original-signer cancellation attack
`originalSignerCancellationForger` on the unweighted variant makes at most `2` total random-oracle
queries and `0` delegation queries. -/
theorem isQueryBounded_originalSignerCancellationForger (d : F.Desc) (m : ℕ)
    (keysWord : List Bool) :
    (F.originalSignerCancellationForger d m keysWord).IsQueryBounded 2 ∧
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => True) (fun q : Bool × List Bool => q.1 = true))
        (F.originalSignerCancellationForger d m keysWord) := by
  unfold originalSignerCancellationForger
  dsimp only
  constructor
  · unfold ProbOracleComp.IsQueryBounded
    rw [show (2 : ℕ) = 1 + (1 + 0) from rfl]
    refine OracleComp.IsCostBounded.bind ?_ fun _ =>
      OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ _
    · rw [OracleComp.isCostBounded_map_iff]
      exact OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) fun _ => 1) (Sum.inr _)
    · rw [OracleComp.isCostBounded_map_iff]
      exact OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) fun _ => 1) (Sum.inr _)
  · refine OracleComp.QueriesSatisfy.bind
        ((OracleComp.queriesSatisfy_map_iff _ _).mpr
          (OracleComp.QueriesSatisfy.query (q := Sum.inr _) rfl)) fun _ =>
      OracleComp.QueriesSatisfy.bind
        ((OracleComp.queriesSatisfy_map_iff _ _).mpr
          (OracleComp.QueriesSatisfy.query (q := Sum.inr _) rfl)) fun _ =>
        OracleComp.QueriesSatisfy.pure _

/-- **Zero-query challenge-collision warrant forger**: sets `warrant = []`,
`commitK = 0 - pkP`, `sigR = 0`, `sigS = []`, making `0` queries (`IsQueryBounded 0`). Whenever
the verifier's lazy oracle maps `Hw([], pkP, commitK)` to all-false bits (`0`), verification passes
for every `Hm` response. -/
@[expose] def zeroChallengeWarrantForger (d : F.Desc) (keysWord : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) :=
  let keys := decodeProxyWarrantKeys.decode keysWord
  let zeroPt := F.toPrimeOrderGroupFamily.schnorrCommitBits (d, [])
  let commitK := F.add (d, zeroPt, F.smul (d, F.order d - 1, keys.pkP))
  pure ([], encWordProxySig ⟨[], commitK, zeroPt, []⟩)

/-- `zeroChallengeWarrantForger` is uniformly strict oracle-PPT in `(d, keysWord)`. -/
@[fun_prop]
theorem isOraclePPTOn_zeroChallengeWarrantForger :
    IsOraclePPTOn (encProd F.encDesc encBits) (encProd encBits encBits)
      (fun p : F.Desc × List Bool => F.zeroChallengeWarrantForger p.1 p.2) := by
  ppt [zeroChallengeWarrantForger]

/-- Instantiating `zeroChallengeWarrantForger` at any poly-time computable group family
`description` yields a uniform oracle-PPT forger. -/
theorem isOraclePPT_zeroChallengeWarrantForger {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc) :
    IsOraclePPT (encProd encBits encBits)
      (fun n keysWord => F.zeroChallengeWarrantForger (description n) keysWord) := by
  have := F.isOraclePPTOn_zeroChallengeWarrantForger
  ppt

private theorem proxyVerifyWord_zeroChallenge_true (d : F.Desc) (m : ℕ)
    (uO uP : F.Carrier d) (eM : BitString m) :
    F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨[], F.encode d (-uP), F.encode d 0, []⟩,
      List.ofFn (fun _ : Fin m => false), List.ofFn eM) = true := by
  have hw0 : (ofBits (List.ofFn (fun _ : Fin m => false)) : ZMod (F.order d)) = 0 := by
    have hfalse : List.ofFn (fun _ : Fin m => false) = List.replicate m false := by
      apply List.ext_getElem <;> simp
    rw [hfalse]
    suffices ∀ k : ℕ, ofBits (List.replicate k false) = 0 by simp [this]
    intro k
    induction k with
    | zero => rfl
    | succ k _ => simp [List.replicate_succ, ofBits]
  rw [F.proxyVerifyWord_encode]
  refine ⟨-uP, 0, rfl, rfl, ?_⟩
  have hnil : (ofBits [] : ZMod (F.order d)) = 0 := by simp [ofBits]
  simp only [hw0, hnil, zero_smul, add_zero, neg_add_cancel, smul_zero]

private theorem mem_support_proxyWarrantNativeKeyGen (d : F.Desc) (n : ℕ)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.proxyWarrantNativeKeyGen n d)).support) :
    ∃ kO kP : ℕ,
      keys = (encProxyWarrantKeys ⟨F.encode d ((kO : ZMod (F.order d)) • F.generator d),
        F.encode d ((kP : ZMod (F.order d)) • F.generator d),
        F.toPrimeOrderGroupFamily.encScalar d (kP : ZMod (F.order d))⟩,
        encProd encBits encBits (F.toPrimeOrderGroupFamily.encScalar d kO,
          F.encode d ((kP : ZMod (F.order d)) • F.generator d))) := by
  dsimp only [proxyWarrantNativeKeyGen, PrimeOrderGroupFamily.schnorrSigKeyGen] at hkeys
  supp_cases hkeys with ⟨_, ⟨kO, _, rfl⟩, _, ⟨kP, _, rfl⟩, rfl⟩
  have hsk (k : ℕ) : (k % F.order d).bits =
      F.toPrimeOrderGroupFamily.encScalar d (k : ZMod (F.order d)) := by
    simp [PrimeOrderGroupFamily.encScalar, encNat_apply, ZMod.val_natCast]
  exact ⟨kO, kP, by simp only [F.smul_encode, hsk]⟩

/-- **Concrete `1 / 2 ^ m` challenge-collision lower bound**: the `0`-query forger
`zeroChallengeWarrantForger` wins `wordProxyWarrantEufCmaGame` with probability at least
`1 / 2 ^ m` for every `(n, d, m)`. -/
theorem inv_two_pow_le_succProbability_wordProxyWarrantEufCmaGame_zeroChallenge
    (d : F.Desc) (m n : ℕ) :
    (1 / 2 ^ m : ℝ≥0) ≤
      Game.succProbability (wordProxyWarrantEufCmaGame (encBitString m)
        (F.proxyWarrantNativeROMScheme n d m) (F.zeroChallengeWarrantForger d)) := by
  classical
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  have hpow : (((1 / 2 ^ m : ℝ≥0) : ℝ≥0∞)) = (Fintype.card (BitString m) : ℝ≥0∞)⁻¹ := by
    simp [one_div]
  rw [hpow]
  unfold wordProxyWarrantEufCmaGame worldGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, eval_world_worldRealize]
  refine Probability.PMF.le_bind_apply_on_support _ fun keys hkeys => ?_
  obtain ⟨kO, kP, rfl⟩ := F.mem_support_proxyWarrantNativeKeyGen d n hkeys
  simp only [zeroChallengeWarrantForger, decodeProxyWarrantKeys.decode_enc,
    ROMSignature.runWith_runLogged_routeWordProgram, ProbOracleComp.runWith_pure, PMF.pure_map,
    PMF.pure_bind, List.map_nil, List.contains_nil, Bool.not_false, Bool.and_true,
    proxyWarrantNativeROMScheme, proxyWarrantEncodedROMScheme, OracleComp.interpret_bind,
    OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind]
  have hzero : F.toPrimeOrderGroupFamily.schnorrCommitBits (d, []) = F.encode d 0 := by
    simp [PrimeOrderGroupFamily.schnorrCommitBits, F.smul_encode, ofBits]
  have hneg : F.add (d, F.encode d 0,
      F.smul (d, F.order d - 1, F.encode d ((kP : ZMod (F.order d)) • F.generator d))) =
      F.encode d (-((kP : ZMod (F.order d)) • F.generator d)) := by
    simp only [F.smul_encode, F.add_encode, zero_add]
    rw [Nat.cast_sub (F.prime_order d).pos, ZMod.natCast_self, zero_sub, Nat.cast_one,
      neg_one_smul]
  rw [hzero, hneg]
  simp only [decodeWordProxySig.decode_enc]
  let uO := (kO : ZMod (F.order d)) • F.generator d
  let uP := (kP : ZMod (F.order d)) • F.generator d
  let qW := proxyHwPoint ([], F.encode d uP, F.encode d (-uP))
  let qM := proxyHmPoint ([], F.encode d (-uP), [], F.encode d 0)
  let c0 : BitString m := fun _ => false
  let verify (c e : BitString m) := F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
    ⟨[], F.encode d (-uP), F.encode d 0, []⟩, List.ofFn c, List.ofFn e)
  let runHm (c : BitString m) (cache : List (List Bool × BitString m)) : ℝ≥0∞ :=
    (((oracle (BitString m) qM).run cache).bind fun eRes => PMF.pure (verify c eRes.1)) true
  have hinner : runHm c0 [(qW, c0)] = 1 := by
    simp only [runHm, verify, c0, F.proxyVerifyWord_zeroChallenge_true]
    simp
  calc (Fintype.card (BitString m) : ℝ≥0∞)⁻¹
      = (oracle (BitString m) qW).run [] (c0, [(qW, c0)]) * 1 := by
        simp [oracle, memoize, StateT.run]
    _ = (oracle (BitString m) qW).run [] (c0, [(qW, c0)]) * runHm c0 [(qW, c0)] := by
        rw [hinner]
    _ ≤ _ := by
        conv_rhs => rw [PMF.bind_apply]
        exact le_tsum (α := ℝ≥0∞)
          (fun a => ((oracle (BitString m) qW).run [] a) * runHm a.1 a.2) (c0, [(qW, c0)])

/-- **Necessity of the challenge-width condition in `warrantEufCma_proxyNativeROMScheme`**: if
`description` is computable in polynomial time and `1 / 2 ^ width n` is not negligible, then
`proxyWarrantNativeROMScheme` unconditionally fails `ProxyWarrantEUFCMA` (proved by the `0`-query
PPT witness `zeroChallengeWarrantForger`). -/
theorem not_proxyWarrantEUFCMA_of_not_negligible {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc) {width : ℕ → ℕ}
    (hnot : ¬ Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ¬ F.ProxyWarrantEUFCMA description width := by
  intro heuf
  apply hnot
  have hneg := Game.Indistinguishable.negligible_succProbability heuf
    (fun n keysWord => F.zeroChallengeWarrantForger (description n) keysWord)
    (F.isOraclePPT_zeroChallengeWarrantForger hdesc)
  exact negligible_of_le hneg fun n =>
    F.inv_two_pow_le_succProbability_wordProxyWarrantEufCmaGame_zeroChallenge
      (description n) (width n) n

end Refutations

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
