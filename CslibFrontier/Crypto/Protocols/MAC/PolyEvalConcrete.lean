/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MAC.CarterWegman.Concrete
public import CslibFrontier.Crypto.Protocols.MAC.GHASH
import CslibFrontier.Crypto.Protocols.MAC.OneTime
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Tactic.Negligible

/-!
# Concrete `Game.SuccWithin` Security for Masked-DUF, Polynomial-Evaluation, and GHASH MACs

This module lifts the masked-DUF one-time MAC theorem
(`CslibFrontier/Crypto/Protocols/MAC/OneTime.lean`, [BonehShoup2023], Lemma 7.11 and Theorem
7.12), polynomial-evaluation hashes (`CslibFrontier/Crypto/Protocols/MAC/PolynomialEvaluation.lean`,
[KatzLindell2020], Theorem 4.17 and Exercise 4.22, locator not verified), and GHASH
(`CslibFrontier/Crypto/Protocols/MAC/GHASH.lean`, [BonehShoup2023], Section 9.7) into concrete
`Game.SuccWithin` security theorems, non-vacuity refutations, and growing-family asymptotic
recoveries.

## Main results

1. **Masked-DUF one-time MAC (`Game.SuccWithin`)**:
   * `succWithin_forgeExperiment_add_uniform_of_duf`: combined Boneh–Shoup Lemma 7.11 + Theorem
     7.12 (`IsDeltaUniversalHash` + uniform pad mask → `Game.SuccWithin` in `forgeExperiment`).
2. **Polynomial-evaluation MACs ([KatzLindell2020], Theorem 4.17 & Exercise 4.22, locator not
   verified)**:
   * `succWithin_oneTime_polyEvalHash`, `succWithin_randomNonceStrong_polyEvalHash`: concrete
     `ℓ n / |F n|` (one-time) and `+ Q.choose 2 / |N n|` (ideal randomized-nonce random-function
     model) security for `PolynomialEvaluation.hash`.
   * `indistinguishable_randomNonceStrong_polyEvalHash_of_negligible`: growing-family asymptotic
     recovery under eventually polynomially bounded query schedules in the ideal random-function
     model.
   * `not_succWithin_oneTime_constantTermHash`, `not_succWithin_oneTime_fixedTopHash_zeroLen`,
     `not_succWithin_oneTime_ascendingHash_zeroLen`: concrete Exercise 4.22 (locator not verified)
     refutations.
3. **GHASH (`Game.SuccWithin`, [BonehShoup2023], Section 9.7)**:
   * `succWithin_nonceStrong_ghashBits`, `succWithin_randomNonceStrong_ghashBits`: concrete ideal
     (truly random pad function) `ℓ n / 2 ^ (w n)` and randomized-nonce `Game.SuccWithin` bounds
     for `ghashBits`.
   * `indistinguishable_nonceStrong_ghashBits_of_negligible`: growing-family asymptotic recovery in
     the ideal random-function model when `2 ^ (-w n)` is negligible.
   * `not_succWithin_oneTime_ghash_raw`: without length-determining encoding, raw GHASH collides
     on `[]` and `[0]` under every key, refuting any `Game.SuccWithin` bound `< 1`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 4.5.2 (Theorem 4.17) and Exercise 4.22 (locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 7.6 (Lemma 7.11, Theorem 7.12) and Section 9.7 (GHASH / GCM).
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Cslib.Crypto.Protocols.CarterWegman
open scoped NNReal

/-! ### Section 1: Concrete `Game.SuccWithin` Security for Masked-DUF MACs -/

section OneTimeConcrete

private theorem isDeltaUniversalHash_coe_div {K M Y : Type} [Fintype K] [Nonempty K] [AddGroup Y]
    {hash : K → M → Y} {ℓ : ℕ}
    (h : IsDeltaUniversalHash (PMF.uniformOfFintype K) hash
      ((ℓ : ENNReal) / (Fintype.card K : ENNReal))) :
    IsDeltaUniversalHash (PMF.uniformOfFintype K) hash
      (((ℓ : ℝ≥0) / (Fintype.card K : ℝ≥0) : ℝ≥0) : ENNReal) := by
  simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := K))),
    ENNReal.coe_natCast] using h

/-- **Concrete masked-DUF one-time MAC security (`Game.SuccWithin`)** ([BonehShoup2023], Lemma 7.11
+ Theorem 7.12): masking an `ε n`-DUF `H n` with an independent uniform pad in `Y n` yields a
strong fresh-pair one-time MAC with `Game.SuccWithin` bound `ε n`. -/
theorem succWithin_forgeExperiment_add_uniform_of_duf {K M Y : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, DecidableEq (M n)] [∀ n, Nontrivial (M n)]
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (Y n)]
    (H : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (h : ∀ n, IsDeltaUniversalHash (PMF.uniformOfFintype (K n)) (H n) (ε n)) :
    Game.SuccWithin
      (fun (A : ∀ k, Unit → ProbOracleComp (fun _ : M k => Y k) (M k × Y k)) n =>
        ProbComp.eval (forgeExperiment (((), ·) <$> ProbComp.uniform (K n × Y n))
          (Signer.ofSign (fun (key : K n × Y n) m => pure (H n key.1 m + key.2))).oneTime
          (fun _ (key : K n × Y n) m t => decide (H n key.1 m + key.2 = t)) freshPair (A n)))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => ε n) := fun n _ A _ =>
  NNReal.coe_le_coe.mp
    (forgeExperiment_hash_freshPair_le (UHF.isPairwiseUnpredictable_add_uniform (h n)) (A n))

end OneTimeConcrete

/-! ### Section 2: Concrete `Game.SuccWithin` Security for Polynomial-Evaluation MACs -/

section PolyEvalConcrete

open PolynomialEvaluation

variable {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

/-- **Concrete one-time Carter–Wegman security for `PolynomialEvaluation.hash`**
([KatzLindell2020], Theorem 4.17, locator not verified): `ℓ n / |F n|` for any injective length
encoding. -/
theorem succWithin_oneTime_polyEvalHash (ℓ : ℕ → ℕ)
    (encodeLength : ∀ n, Fin (ℓ n) → F n)
    (hencode : ∀ n, Function.Injective (encodeLength n)) :
    Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (Message (F k) (ℓ k)) (F k)) n =>
        oneTimeGame (PMF.uniformOfFintype (F n)) (PolynomialEvaluation.hash (encodeLength n))
          (A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => (ℓ n : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) :=
  succWithin_oneTimeGame (fun n => PMF.uniformOfFintype (F n))
    (fun n => PolynomialEvaluation.hash (encodeLength n))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_hash (hencode n)))

/-- **Sharp concrete ideal randomized-nonce SUF-CMA security for `PolynomialEvaluation.hash`**
(truly random pad function): `Q.choose 2 / |N n| + max (ℓ n / |F n|) (1 / |F n|)`. -/
theorem succWithin_randomNonceStrong_polyEvalHash {N : ℕ → Type}
    [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)] [∀ n, DecidableEq (N n)]
    (ℓ : ℕ → ℕ) (encodeLength : ∀ n, Fin (ℓ n) → F n)
    (hencode : ∀ n, Function.Injective (encodeLength n)) :
    Game.SuccWithin
      (fun (A : ∀ k, RandomNonceForger (Message (F k) (ℓ k)) (N k) (F k)) n =>
        randomNonceStrongGame (PMF.uniformOfFintype (F n))
          (PolynomialEvaluation.hash (encodeLength n)) (A n))
      WithinRandomNonceQueries
      (fun n Q => randomNonceSharpBound (Fintype.card (N n)) (Fintype.card (F n))
        ((ℓ n : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) Q) :=
  succWithin_randomNonceStrongGame_sharp (fun n => PMF.uniformOfFintype (F n))
    (fun n => PolynomialEvaluation.hash (encodeLength n))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_hash (hencode n)))

/-- **Growing-family asymptotic recovery for ideal randomized-nonce `PolynomialEvaluation.hash`**
(truly random pad function): when `ℓ` is polynomially bounded and both `1 / |F n|` and `1 / |N n|`
are negligible, every eventually polynomially query-bounded `RandomNonceForger` family has
negligible SUF-CMA forgery probability. -/
theorem indistinguishable_randomNonceStrong_polyEvalHash_of_negligible {N : ℕ → Type}
    [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)] [∀ n, DecidableEq (N n)]
    (ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ)
    (encodeLength : ∀ n, Fin (ℓ n) → F n) (hencode : ∀ n, Function.Injective (encodeLength n))
    (hN : Negligible fun n => (Fintype.card (N n) : ℝ≥0)⁻¹)
    (hF : Negligible fun n => (Fintype.card (F n) : ℝ≥0)⁻¹) :
    Game.Indistinguishable
      (fun (A : ∀ k, RandomNonceForger (Message (F k) (ℓ k)) (N k) (F k)) n =>
        randomNonceStrongGame (PMF.uniformOfFintype (F n))
          (PolynomialEvaluation.hash (encodeLength n)) (A n))
      (fun _ _ => PMF.pure false)
      (fun A => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧
        ∀ᶠ n in Filter.atTop, WithinRandomNonceQueries n (Q n) A) :=
  indistinguishable_randomNonceStrongGame_of_negligible
    (fun n => PMF.uniformOfFintype (F n))
    (fun n => PolynomialEvaluation.hash (encodeLength n))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_hash (hencode n)))
    hN hF (by negligible)

private theorem not_succWithin_oneTime_nilSingleton (ℓ : ℕ → ℕ) (hℓpos : ∀ k, 0 < ℓ k)
    (h : ∀ k, F k → Message (F k) (ℓ k) → F k) {n : ℕ} (h1 : 1 < ℓ n) (x d : F n)
    (hdiff : ∀ k, h n k ⟨[x], by simpa using h1⟩ - h n k ⟨[], by simp; omega⟩ = d)
    {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (Message (F k) (ℓ k)) (F k)) k =>
        oneTimeGame (PMF.uniformOfFintype (F k)) (h k) (A k))
      (fun _ (_ : Unit) _ => True) ε := by
  have (k : ℕ) : Nonempty (Message (F k) (ℓ k)) := ⟨⟨[], by simpa using hℓpos k⟩⟩
  exact not_succWithin_oneTimeGame_of_constDiff (fun k => PMF.uniformOfFintype (F k)) h
    ⟨[], by simp; omega⟩ ⟨[x], by simpa using h1⟩ (by simp) d hdiff hlt

/-- **Concrete non-vacuity refutation for `constantTermHash`** ([KatzLindell2020], Exercise
4.22(b), locator not verified): for `1 < ℓ n` and any length encoding, querying `[]` and forging
`[0]` with tag shift `encodeLength n 1 - encodeLength n 0` succeeds with probability `1`, refuting
any bound `< 1`. -/
theorem not_succWithin_oneTime_constantTermHash (ℓ : ℕ → ℕ) (hℓpos : ∀ k, 0 < ℓ k)
    (encodeLength : ∀ n, Fin (ℓ n) → F n)
    {n : ℕ} (h1 : 1 < ℓ n) {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (Message (F k) (ℓ k)) (F k)) k =>
        oneTimeGame (PMF.uniformOfFintype (F k)) (constantTermHash (encodeLength k)) (A k))
      (fun _ (_ : Unit) _ => True) ε := by
  refine not_succWithin_oneTime_nilSingleton ℓ hℓpos
    (fun k => constantTermHash (encodeLength k)) h1 0
    (encodeLength n ⟨1, h1⟩ - encodeLength n ⟨0, by omega⟩) (fun k => ?_) hlt
  simp [constantTermHash, coefficients]

/-- **Concrete non-vacuity refutation for `fixedTopHash` when `encodeLength n 1 = 0`**
([KatzLindell2020], Exercise 4.22(a), negative part, locator not verified): `[]` and
`[encodeLength n 0]` collide under every key, so `oneTimeDiffForger` wins `oneTimeGame` with
probability `1`. -/
theorem not_succWithin_oneTime_fixedTopHash_zeroLen (ℓ : ℕ → ℕ) (hℓpos : ∀ k, 0 < ℓ k)
    (encodeLength : ∀ n, Fin (ℓ n) → F n)
    {n : ℕ} (h1 : 1 < ℓ n) (hzero : encodeLength n ⟨1, h1⟩ = 0)
    {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (Message (F k) (ℓ k)) (F k)) k =>
        oneTimeGame (PMF.uniformOfFintype (F k)) (fixedTopHash (encodeLength k)) (A k))
      (fun _ (_ : Unit) _ => True) ε := by
  refine not_succWithin_oneTime_nilSingleton ℓ hℓpos
    (fun k => fixedTopHash (encodeLength k)) h1 (encodeLength n ⟨0, by omega⟩) 0 (fun k => ?_) hlt
  have hpow : k ^ (ℓ n - 1) = k ^ (ℓ n - 2) * k := by
    rw [← pow_succ]; congr 1; omega
  simp [fixedTopHash, PolynomialEvaluation.hash, coefficients, ascendingEval, hzero, hpow]
  ring

/-- **Concrete non-vacuity refutation for `ascendingHash` when `encodeLength n 1 = 0`**
([KatzLindell2020], Exercise 4.22(c), negative part, locator not verified): `[]` and
`[encodeLength n 0]` collide under every key, refuting any bound `< 1`. -/
theorem not_succWithin_oneTime_ascendingHash_zeroLen (ℓ : ℕ → ℕ) (hℓpos : ∀ k, 0 < ℓ k)
    (encodeLength : ∀ n, Fin (ℓ n) → F n)
    {n : ℕ} (h1 : 1 < ℓ n) (hzero : encodeLength n ⟨1, h1⟩ = 0)
    {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (Message (F k) (ℓ k)) (F k)) k =>
        oneTimeGame (PMF.uniformOfFintype (F k)) (ascendingHash (encodeLength k)) (A k))
      (fun _ (_ : Unit) _ => True) ε := by
  refine not_succWithin_oneTime_nilSingleton ℓ hℓpos
    (fun k => ascendingHash (encodeLength k)) h1 (encodeLength n ⟨0, by omega⟩) 0 (fun k => ?_) hlt
  simp [ascendingHash, coefficients, ascendingEval, hzero]

end PolyEvalConcrete

/-! ### Section 3: Concrete `Game.SuccWithin` Security for GHASH MACs -/

section GHASHConcrete

/-- **Concrete non-vacuity refutation for unpadded raw `ghash`** ([BonehShoup2023], §9.7):
without a length block, `[]` and `[0]` collide under every key (`ghash_cons_zero`), so
`oneTimeDiffForger` wins `oneTimeGame` with probability `1` whenever `1 ≤ ℓ n`, refuting any
bound `< 1`. -/
theorem not_succWithin_oneTime_ghash_raw {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (ℓ : ℕ → ℕ) {n : ℕ} (hℓ : 1 ≤ ℓ n) {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger {z : List (F k) // z.length ≤ ℓ k} (F k)) k =>
        oneTimeGame (PMF.uniformOfFintype (F k))
          (fun key (z : {z : List (F k) // z.length ≤ ℓ k}) => ghash key z.val) (A k))
      (fun _ (_ : Unit) _ => True) ε := by
  have (k : ℕ) : Nonempty {z : List (F k) // z.length ≤ ℓ k} := ⟨⟨[], Nat.zero_le _⟩⟩
  let m₀ : {z : List (F n) // z.length ≤ ℓ n} := ⟨[], Nat.zero_le _⟩
  let m₁ : {z : List (F n) // z.length ≤ ℓ n} := ⟨[0], hℓ⟩
  refine not_succWithin_oneTimeGame_of_constDiff (fun k => PMF.uniformOfFintype (F k))
    (fun k key (z : {z : List (F k) // z.length ≤ ℓ k}) => ghash key z.val)
    m₀ m₁ (by simp [m₀, m₁]) 0 (fun key => ?_) hlt
  simp [m₀, m₁, ghash_cons_zero]

private theorem isDeltaUniversalHash_ghashBits_nnreal {F X : Type} [Field F] {w ℓ : ℕ}
    (e : F ≃+ BitString w) (enc : X → List (BitString w)) (hinj : Function.Injective enc)
    (hlast : ∀ x x', (enc x).getLastD 0 = (enc x').getLastD 0 → (enc x).length = (enc x').length)
    (hlen : ∀ x, (enc x).length ≤ ℓ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString w))
      (fun k x => ghashBits e k (enc x)) (((ℓ : ℝ≥0) / (2 : ℝ≥0) ^ w : ℝ≥0) : ENNReal) := by
  simpa only [ENNReal.coe_div (pow_ne_zero w two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat] using isDeltaUniversalHash_ghashBits e enc hinj hlast hlen

/-- **Concrete ideal nonce-based SUF-CMA security for `ghashBits`** (truly random pad function):
`max (ℓ n / 2 ^ (w n)) (2 ^ (w n))⁻¹`. -/
theorem succWithin_nonceStrong_ghashBits {F X N : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]
    (w ℓ : ℕ → ℕ) (e : ∀ n, F n ≃+ BitString (w n))
    (enc : ∀ n, X n → List (BitString (w n)))
    (hinj : ∀ n, Function.Injective (enc n))
    (hlast : ∀ n x x', (enc n x).getLastD 0 = (enc n x').getLastD 0 →
      (enc n x).length = (enc n x').length)
    (hlen : ∀ n x, (enc n x).length ≤ ℓ n) :
    Game.SuccWithin
      (fun (A : ∀ k, NonceForger (X k) (N k) (BitString (w k))) n =>
        nonceStrongGame (PMF.uniformOfFintype (BitString (w n)))
          (fun k x => ghashBits (e n) k (enc n x)) (A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => max ((ℓ n : ℝ≥0) / (2 : ℝ≥0) ^ (w n)) ((2 : ℝ≥0) ^ (w n))⁻¹) := by
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    succWithin_nonceStrongGame (fun n => PMF.uniformOfFintype (BitString (w n)))
      (fun n k x => ghashBits (e n) k (enc n x))
      (fun n => isDeltaUniversalHash_ghashBits_nnreal (e n) (enc n) (hinj n) (hlast n) (hlen n))

/-- **Sharp concrete ideal randomized-nonce SUF-CMA security for `ghashBits`** (truly random pad
function): `Q.choose 2 / |N n| + max (ℓ n / 2 ^ (w n)) (2 ^ (w n))⁻¹`. -/
theorem succWithin_randomNonceStrong_ghashBits {F X N : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)] [∀ n, DecidableEq (N n)]
    (w ℓ : ℕ → ℕ) (e : ∀ n, F n ≃+ BitString (w n))
    (enc : ∀ n, X n → List (BitString (w n)))
    (hinj : ∀ n, Function.Injective (enc n))
    (hlast : ∀ n x x', (enc n x).getLastD 0 = (enc n x').getLastD 0 →
      (enc n x).length = (enc n x').length)
    (hlen : ∀ n x, (enc n x).length ≤ ℓ n) :
    Game.SuccWithin
      (fun (A : ∀ k, RandomNonceForger (X k) (N k) (BitString (w k))) n =>
        randomNonceStrongGame (PMF.uniformOfFintype (BitString (w n)))
          (fun k x => ghashBits (e n) k (enc n x)) (A n))
      WithinRandomNonceQueries
      (fun n Q => randomNonceSharpBound (Fintype.card (N n)) (2 ^ (w n))
        ((ℓ n : ℝ≥0) / (2 : ℝ≥0) ^ (w n)) Q) := by
  simpa only [BitString.card] using
    succWithin_randomNonceStrongGame_sharp (fun n => PMF.uniformOfFintype (BitString (w n)))
      (fun n k x => ghashBits (e n) k (enc n x))
      (fun n => isDeltaUniversalHash_ghashBits_nnreal (e n) (enc n) (hinj n) (hlast n) (hlen n))

/-- **Growing-family asymptotic recovery for ideal nonce-based `ghashBits`** (truly random pad
function): when `ℓ` is polynomially bounded and `2 ^ (-w n)` is negligible, every unbounded
`NonceForger` family has negligible SUF-CMA forgery probability. -/
theorem indistinguishable_nonceStrong_ghashBits_of_negligible {F X N : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]
    (w ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ)
    (hw : Negligible fun n => ((2 : ℝ≥0) ^ (w n))⁻¹)
    (e : ∀ n, F n ≃+ BitString (w n)) (enc : ∀ n, X n → List (BitString (w n)))
    (hinj : ∀ n, Function.Injective (enc n))
    (hlast : ∀ n x x', (enc n x).getLastD 0 = (enc n x').getLastD 0 →
      (enc n x).length = (enc n x').length)
    (hlen : ∀ n x, (enc n x).length ≤ ℓ n) :
    Game.Indistinguishable
      (fun (A : ∀ k, NonceForger (X k) (N k) (BitString (w k))) n =>
        nonceStrongGame (PMF.uniformOfFintype (BitString (w n)))
          (fun k x => ghashBits (e n) k (enc n x)) (A n))
      (fun _ _ => PMF.pure false)
      (fun _ => True) := by
  refine (succWithin_nonceStrong_ghashBits w ℓ e enc hinj hlast hlen).indistinguishable_pure_false
    (fun _ : ℕ → Unit => True)
    (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩)
    (fun _ _ => ?_)
  negligible

end GHASHConcrete

end Cslib.Crypto
