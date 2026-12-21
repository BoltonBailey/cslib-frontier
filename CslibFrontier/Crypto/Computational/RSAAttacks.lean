/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Computational.RSACommonRoot
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import Mathlib.Data.Nat.ChineseRemainder
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Algebra.Group.ZPowCoprime
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Attacks on plain RSA, factoring from RSA secrets, and the RSA-to-factoring hierarchy

Algebraic attacks on plain (textbook) RSA encryption `c = m ^ e % N` (`rsaEval`), the elementary
steps that recover the factorization of `N` from secret RSA data, and the polynomial-time
reductions connecting `RSAOneWay`, `RSAKeyRecoveryHard`, `TotientHard`, and
`ModulusFactoringHard`.

* **Malleability.** `rsaEval` is multiplicative, so anyone can turn an encryption of `m` into an
  encryption of `m * s % N`.
* **Common modulus.** Two encryptions `c₁`, `c₂` of the same unit `m` under one modulus `N` and
  coprime exponents `e₁, e₂` reveal `m`: Shamir's trick `commonRoot N e₂ e₁ c₁ c₂` from
  `RSACommonRoot.lean` returns `m % N` (`commonRoot_rsaEval`).
* **Small messages and the broadcast attack.** If `m ^ e < N`, the ciphertext is `m ^ e` over the
  integers, so `m` is its integer `e`-th root. If the same `m` is sent to receivers with pairwise
  coprime moduli whose product exceeds `m ^ e`, the Chinese remainder combination of the
  ciphertexts is again `m ^ e`.
* **Factoring from `φ(N)` and `TotientHard ↔ ModulusFactoringHard`.** `N = p * q` and
  `φ(N) = (p - 1) * (q - 1)` determine `p + q` and `(p - q) ^ 2`, hence `p` and `q` in polynomial
  time (`factorOfTotient`, `computableInPolyTime_factorOfTotient`), giving the polynomial-time
  equivalence `totientHard_iff_modulusFactoringHard` (after [KatzLindell2020], Theorem 9.49;
  locator not verified).
* **Computing `d` from `φ(N)` and `RSAOneWay ⇒ RSAKeyRecoveryHard ⇒ TotientHard ⇔
  ModulusFactoringHard`.** Given `(N, e)` and `φ(N)`, the unsigned extended Euclidean algorithm
  `BinaryGcd.modInv e φ(N)` recovers a valid private exponent `d'`, and `rsaInvert N d'` inverts
  `rsaEval N e` on all residues modulo `N` (`RSAOneWay.rsaKeyRecoveryHard`,
  `RSAOneWay.totientHard`, `RSAOneWay.modulusFactoringHard`).
* **Factoring from `x ^ 2 ≡ y ^ 2 [MOD N]`, nontrivial square roots of `1`, and `(N, e, d)`.**
  Any `x, y` with `x ^ 2 ≡ y ^ 2 [MOD N]`, `x ≢ y [MOD N]`, and `x + y ≢ 0 [MOD N]` yield a proper
  factor `gcd(x + y, N)` of `N`, and `gcd(x - y, N)` when `y ≤ x` (`gcd_sub_proper_of_sq_modEq`,
  `gcd_add_proper_of_sq_modEq`) [Boneh–Shoup, §16.4.1, p. 697][BonehShoup2023]. Taking `y = 1`
  recovers the nontrivial-square-root factoring lemmas `gcd_sub_one_proper_of_sq_modEq_one` and
  `gcd_add_one_proper_of_sq_modEq_one` [Arora–Barak, Lemma 20.24][AroraBarak07], and every unit
  `x` modulo `N` satisfies `x ^ (e * d - 1) ≡ 1`.

## Main definitions

* `Cslib.Crypto.factorOfTotient`: the two factors of `N` computed from `N` and `φ(N)`.
* `Cslib.Crypto.totientGame`, `Cslib.Crypto.TotientHard`, `Cslib.Crypto.factorToTotient`,
  `Cslib.Crypto.totientToFactor`: the Euler totient computation experiment, assumption, and PPT
  reductions to and from integer factoring.
* `Cslib.Crypto.rsaKeyRecoveryGame`, `Cslib.Crypto.RSAKeyRecoveryHard`,
  `Cslib.Crypto.totientToKeyRecovery`, `Cslib.Crypto.keyRecoveryToRSA`,
  `Cslib.Crypto.factorToRSA`: the RSA private-exponent recovery experiment, assumption, and PPT
  reductions to totient computation, integer factoring, and RSA inversion.

## Main results

* `Cslib.Crypto.rsaEval_mul`, `Cslib.Crypto.rsaInvert_rsaEval_mul`: plain RSA is multiplicatively
  homomorphic, and the blinded ciphertext decrypts to `m * s % N`.
* `Cslib.Crypto.commonRoot_rsaEval`: the common-modulus attack `commonRoot N e₂ e₁ c₁ c₂` recovers
  `m % N` for every unit `m` and coprime `e₁`, `e₂`.
* `Cslib.Crypto.rsaEval_eq_pow_of_pow_lt`, `Cslib.Crypto.eq_of_pow_eq_rsaEval`: a short message is
  the unique integer `e`-th root of its ciphertext.
* `Cslib.Crypto.chineseRemainderOfList_rsaEval_eq_pow`: the broadcast attack.
* `Cslib.Crypto.factorOfTotient_eq`, `Cslib.Crypto.RSADesc.factorOfTotient_eq`,
  `Cslib.Crypto.computableInPolyTime_factorOfTotient`: factoring from `φ(N)` in polynomial time.
* `Cslib.Crypto.totientHard_iff_modulusFactoringHard`: computing `φ(N)` from `N = p * q` is
  polynomial-time equivalent to factoring `N` (after [KatzLindell2020], Theorem 9.49; locator not
  verified).
* `Cslib.Crypto.RSAKeyRecoveryHard.totientHard`,
  `Cslib.Crypto.RSAKeyRecoveryHard.modulusFactoringHard`,
  `Cslib.Crypto.RSAOneWay.rsaKeyRecoveryHard`, `Cslib.Crypto.RSAOneWay.totientHard`,
  `Cslib.Crypto.RSAOneWay.modulusFactoringHard`:
  `RSAOneWay` implies private-exponent recovery hardness, totient hardness, and integer factoring
  hardness.
* `Cslib.Crypto.gcd_sub_proper_of_sq_modEq`, `Cslib.Crypto.gcd_add_proper_of_sq_modEq`,
  `Cslib.Crypto.gcd_sub_one_proper_of_sq_modEq_one`,
  `Cslib.Crypto.gcd_add_one_proper_of_sq_modEq_one`,
  `Cslib.Crypto.RSADesc.pow_mul_sub_one_modEq_one`, `Cslib.Crypto.RSADesc.gcd_sub_one_proper`,
  `Cslib.Crypto.RSADesc.gcd_add_one_proper`: factoring from `x ^ 2 ≡ y ^ 2 [MOD N]`, from a
  nontrivial square root of `1` modulo `N`, and the number-theoretic steps of factoring from
  `(N, e, d)`.

## Implementation notes

The common-modulus attack is the program `commonRoot` of `RSACommonRoot.lean` on the two
ciphertexts, so `computableInPolyTime_commonRoot` is its polynomial-time certificate; its
correctness statement requires coprime exponents and `m` coprime to `N`.

The deterministic polynomial-time reductions
`TotientHard gen ↔ ModulusFactoringHard (fun n => (gen n).map RSADesc.modulus)` ([KatzLindell2020],
Theorem 9.49; locator not verified) and `RSAOneWay gen → RSAKeyRecoveryHard gen → TotientHard gen`
are proved in full.
The two statements on factoring from `(N, e, d)` are the deterministic ingredients of the reverse
direction `ModulusFactoringHard → RSAKeyRecoveryHard` ([KatzLindell2020], Theorem 9.50 and
Corollary 9.51, Section 9.2.5; locator not verified), which also needs the probability bound that a
random unit leads to a nontrivial square root of `1`; that probabilistic algorithm and its analysis
are not formalized here, so Theorem 9.50 and Corollary 9.51 themselves are not claimed. For
`x ^ 2 ≡ y ^ 2 [MOD N]` ([BonehShoup2023], Section 16.4.1, p. 697), only the deterministic
gcd-factoring conclusion is formalized; the heuristic probability over random `x, y` is excluded.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (2007 draft)][AroraBarak07],
  Lemma 20.24.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020],
  Section 9.2.5, pp. 333–336 (Theorem 9.49, Theorem 9.50, and Corollary 9.51; locator not verified)
  and Section 12.5.1, pp. 436–440 (plain RSA encryption Construction 12.26 and its attacks for
  small messages and for one message sent to several receivers; locator not verified).
  This is the source of the definitions.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 16.4.1, p. 697 (factoring from `x ^ 2 ≡ y ^ 2 [MOD N]`); context only for the
  remainder: the book has no private-exponent recovery experiment, Section 10.3, Attack Game 10.3
  (p. 404) and Definition 10.5 (p. 405) state the RSA assumption, and Section 16.4, p. 696, gives
  the algorithm that factors `N`, computes `d` and then inverts.
-/

public section

namespace Cslib.Crypto

/-! ### Malleability -/

/-- Plain RSA is multiplicatively homomorphic: the encryption of a product is the product of the
encryptions, reduced modulo `N`. -/
theorem rsaEval_mul (N e m s : ℕ) :
    rsaEval N e (m * s) = rsaEval N e m * rsaEval N e s % N := by
  rw [rsaEval, rsaEval, rsaEval, mul_pow, Nat.mul_mod]

/-- Malleability of plain RSA: multiplying a ciphertext of `m` by the encryption of any `s` gives
a ciphertext that decrypts to `m * s % N`. -/
theorem rsaInvert_rsaEval_mul (desc : RSADesc) (m s : ℕ) :
    rsaInvert desc.modulus desc.d
        (rsaEval desc.modulus desc.e m * rsaEval desc.modulus desc.e s % desc.modulus) =
      m * s % desc.modulus := by
  rw [← rsaEval_mul, rsaEval, Nat.pow_mod]
  exact rsaInvert_rsaEval desc (Nat.mod_lt _ desc.modulus_pos)

/-! ### Common modulus -/

/-- The common-modulus attack on plain RSA: from the encryptions `c₁ = rsaEval N e₁ m` and
`c₂ = rsaEval N e₂ m` of one message `m` under the same modulus `N` and coprime exponents `e₁`,
`e₂`, Shamir's trick `commonRoot N e₂ e₁ c₁ c₂` recovers `m % N` whenever `m` is coprime to `N`.
The attack is therefore the program `commonRoot` on the ciphertexts, and
`computableInPolyTime_commonRoot` at `(N, e₂, e₁, c₁, c₂)` is its polynomial-time certificate. -/
theorem commonRoot_rsaEval {N e₁ e₂ m : ℕ} (he : Nat.Coprime e₁ e₂) (hm : Nat.Coprime m N) :
    commonRoot N e₂ e₁ (rsaEval N e₁ m) (rsaEval N e₂ m) = m % N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : m = 1 := Nat.coprime_zero_right m |>.mp hm
    simp [commonRoot, rsaEval, Turing.MultiTapeTM.powMod]
  have hc (k : ℕ) : Nat.Coprime (rsaEval N k m) N :=
    (Nat.mod_modEq (m ^ k) N).gcd_eq.trans (Nat.Coprime.pow_left k hm)
  have h : rsaEval N e₁ m ^ e₂ ≡ rsaEval N e₂ m ^ e₁ [MOD N] := by
    simp only [rsaEval, Nat.ModEq, ← Nat.pow_mod, ← pow_mul, mul_comm]
  set x := commonRoot N e₂ e₁ (rsaEval N e₁ m) (rsaEval N e₂ m)
  let u := ZMod.unitOfCoprime m hm
  let v := ZMod.unitOfCoprime x (commonRoot_coprime hN he.symm (hc e₁) (hc e₂) h)
  have hpow (k : ℕ) (hk : x ^ k ≡ rsaEval N k m [MOD N]) : v ^ (k : ℤ) = u ^ (k : ℤ) := by
    ext
    simpa [u, v, rsaEval, ← Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk
  have hbezout : (e₂ : ℤ) * Nat.gcdA e₂ e₁ + e₁ * Nat.gcdB e₂ e₁ = 1 := by
    simpa [he.symm.gcd_eq_one] using (Nat.gcd_eq_gcd_ab e₂ e₁).symm
  have hvu : v = u :=
    (eq_zpow_mul_zpow_of_zpow_eq hbezout (hpow e₂ (commonRoot_pow_modEq_right hN he.symm (hc e₁) h))
      (hpow e₁ (commonRoot_pow_modEq_left hN he.symm (hc e₁) h))).trans
      (eq_zpow_mul_zpow_of_zpow_eq hbezout rfl rfl).symm
  rw [← Nat.mod_eq_of_lt (show x < N from commonRoot_lt hN _ _ _ _), ← ZMod.natCast_eq_natCast_iff']
  simpa only [v, u, ZMod.coe_unitOfCoprime] using congrArg Units.val hvu

/-! ### Small messages and the broadcast attack -/

/-- For a short message, `m ^ e < N`, plain RSA performs no modular reduction: the ciphertext is
`m ^ e` over the integers. -/
theorem rsaEval_eq_pow_of_pow_lt {N e m : ℕ} (hsmall : m ^ e < N) : rsaEval N e m = m ^ e :=
  Nat.mod_eq_of_lt hsmall

/-- A short message is the unique integer `e`-th root of its ciphertext, so it is recovered by an
integer root computation. -/
theorem eq_of_pow_eq_rsaEval {N e m m' : ℕ} (he : e ≠ 0) (hsmall : m ^ e < N)
    (hroot : m' ^ e = rsaEval N e m) : m' = m :=
  Nat.pow_left_injective he (hroot.trans (rsaEval_eq_pow_of_pow_lt hsmall))

/-- The broadcast attack: if one message `m` is encrypted under pairwise coprime moduli `N i`
(`i ∈ l`) with a common exponent `e` and `m ^ e` is smaller than the product of the moduli, then
the Chinese remainder combination of the ciphertexts is `m ^ e` over the integers. -/
theorem chineseRemainderOfList_rsaEval_eq_pow {ι : Type*} {N : ι → ℕ} {e m : ℕ} (l : List ι)
    (co : l.Pairwise (Function.onFun Nat.Coprime N)) (hN : ∀ i ∈ l, N i ≠ 0)
    (hsmall : m ^ e < (l.map N).prod) :
    (Nat.chineseRemainderOfList (fun i => rsaEval (N i) e m) N l co : ℕ) = m ^ e := by
  have hmod := (Nat.chineseRemainderOfList_modEq_unique (z := m ^ e)
    (fun i => rsaEval (N i) e m) N l co fun _ _ => (Nat.mod_modEq _ _).symm).symm
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (Nat.chineseRemainderOfList_lt_prod _ N l co hN),
    Nat.mod_eq_of_lt hsmall] at hmod

/-- The broadcast attack recovers the message: `m` is the unique integer `e`-th root of the Chinese
remainder combination of its ciphertexts. -/
theorem eq_of_pow_eq_chineseRemainderOfList_rsaEval {ι : Type*} {N : ι → ℕ} {e m m' : ℕ}
    (he : e ≠ 0) (l : List ι) (co : l.Pairwise (Function.onFun Nat.Coprime N))
    (hN : ∀ i ∈ l, N i ≠ 0)
    (hsmall : m ^ e < (l.map N).prod)
    (hroot : m' ^ e = Nat.chineseRemainderOfList (fun i => rsaEval (N i) e m) N l co) :
    m' = m :=
  Nat.pow_left_injective he (hroot.trans (chineseRemainderOfList_rsaEval_eq_pow l co hN hsmall))

/-! ### Factoring from `φ(N)` -/

/-- The factors of `N` computed from `N` and `φ = φ(N)`: with `s = N + 1 - φ` (which is `p + q`)
and `r = ⌊√(s ^ 2 - 4 * N)⌋` (which is `|p - q|`), output `((s + r) / 2, (s - r) / 2)`. -/
@[expose] def factorOfTotient (N φ : ℕ) : ℕ × ℕ :=
  ((N + 1 - φ + Nat.sqrt ((N + 1 - φ) ^ 2 - 4 * N)) / 2,
    (N + 1 - φ - Nat.sqrt ((N + 1 - φ) ^ 2 - 4 * N)) / 2)

/-- For positive `q ≤ p`, `factorOfTotient` recovers `(p, q)` from `p * q` and
`(p - 1) * (q - 1)`. -/
theorem factorOfTotient_eq {p q : ℕ} (hq : 0 < q) (hqp : q ≤ p) :
    factorOfTotient (p * q) ((p - 1) * (q - 1)) = (p, q) := by
  have hsum : p * q + 1 - (p - 1) * (q - 1) = p + q := Nat.sub_eq_of_eq_add <| by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    ring
  have hdisc : (p + q) ^ 2 - 4 * (p * q) = (p - q) ^ 2 := Nat.sub_eq_of_eq_add <| by
    zify [hqp]
    ring
  rw [factorOfTotient, hsum, hdisc, Nat.sqrt_eq']
  ext <;> dsimp only <;> omega

/-! ### Factoring from `x ^ 2 ≡ y ^ 2`, nontrivial square roots of `1`, and `(N, e, d)` -/

/-- If `N > 1` divides `a * b` without dividing either `a` or `b`, then `gcd(a, N)` is a proper
factor of `N`. -/
private theorem proper_gcd_of_dvd_mul {N a b : ℕ} (hN : 1 < N) (hdvd : N ∣ a * b)
    (ha : ¬ N ∣ a) (hb : ¬ N ∣ b) : 1 < Nat.gcd a N ∧ Nat.gcd a N < N :=
  ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨(Nat.gcd_pos_of_pos_right a (by omega)).ne',
      fun h1 => hb (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm h1) hdvd)⟩,
    lt_of_le_of_ne (Nat.gcd_le_right a (by omega)) fun h => ha (h ▸ Nat.gcd_dvd_left a N)⟩

/-- If `x ^ 2 ≡ y ^ 2 [MOD N]` and `x ≢ y [MOD N]`, then `1 < N`. -/
private theorem one_lt_of_sq_modEq {N x y : ℕ} (hsq : x ^ 2 ≡ y ^ 2 [MOD N])
    (hsub : ¬ x ≡ y [MOD N]) : 1 < N := by
  rcases N with _ | _ | N
  · exact absurd (Nat.modEq_zero_iff.mpr
      (Nat.pow_left_injective two_ne_zero (Nat.modEq_zero_iff.mp hsq))) hsub
  · exact absurd Nat.modEq_one hsub
  · omega

/-- If `y ≤ x` and `x ^ 2 ≡ y ^ 2 [MOD N]`, then `N ∣ (x - y) * (x + y)`. -/
private theorem dvd_sub_mul_add_of_sq_modEq {N x y : ℕ} (hyx : y ≤ x)
    (hsq : x ^ 2 ≡ y ^ 2 [MOD N]) : N ∣ (x - y) * (x + y) :=
  mul_comm (x + y) (x - y) ▸ Nat.pow_two_sub_pow_two x y ▸
    (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hyx 2)).mp hsq.symm

/-- **Square-congruence factoring (`gcd(x - y, N)`)**: for any `N` and `y ≤ x`, if
`x ^ 2 ≡ y ^ 2 [MOD N]`, `x ≢ y [MOD N]`, and `x + y ≢ 0 [MOD N]`, then `gcd(x - y, N)` is a
proper factor of `N` [Boneh–Shoup, §16.4.1, p. 697][BonehShoup2023]. -/
theorem gcd_sub_proper_of_sq_modEq {N x y : ℕ} (hyx : y ≤ x)
    (hsq : x ^ 2 ≡ y ^ 2 [MOD N]) (hsub : ¬ x ≡ y [MOD N]) (hadd : ¬ x + y ≡ 0 [MOD N]) :
    1 < Nat.gcd (x - y) N ∧ Nat.gcd (x - y) N < N :=
  proper_gcd_of_dvd_mul (one_lt_of_sq_modEq hsq hsub) (dvd_sub_mul_add_of_sq_modEq hyx hsq)
    (fun h => hsub ((Nat.modEq_iff_dvd' hyx).mpr h).symm)
    (fun h => hadd (Nat.modEq_zero_iff_dvd.mpr h))

/-- **Square-congruence factoring (`gcd(x + y, N)`)**: for any `N`, `x`, and `y`, if
`x ^ 2 ≡ y ^ 2 [MOD N]`, `x ≢ y [MOD N]`, and `x + y ≢ 0 [MOD N]`, then `gcd(x + y, N)` is a
proper factor of `N` [Boneh–Shoup, §16.4.1, p. 697][BonehShoup2023]. -/
theorem gcd_add_proper_of_sq_modEq {N x y : ℕ} (hsq : x ^ 2 ≡ y ^ 2 [MOD N])
    (hsub : ¬ x ≡ y [MOD N]) (hadd : ¬ x + y ≡ 0 [MOD N]) :
    1 < Nat.gcd (x + y) N ∧ Nat.gcd (x + y) N < N := by
  wlog hyx : y ≤ x generalizing x y
  · exact add_comm y x ▸ this hsq.symm (hsub ·.symm) (add_comm x y ▸ hadd) (by omega)
  exact proper_gcd_of_dvd_mul (one_lt_of_sq_modEq hsq hsub)
    (mul_comm (x - y) (x + y) ▸ dvd_sub_mul_add_of_sq_modEq hyx hsq)
    (fun h => hadd (Nat.modEq_zero_iff_dvd.mpr h))
    (fun h => hsub ((Nat.modEq_iff_dvd' hyx).mpr h).symm)

/-- **Nontrivial square root of `1` gives a proper factor (`gcd(y - 1, N)`)**: for any `N` and `y`,
if `y ^ 2 ≡ 1 [MOD N]`, `y ≢ 1 [MOD N]`, and `y + 1 ≢ 0 [MOD N]`, then `gcd(y - 1, N)` is a proper
factor of `N` [Arora–Barak, Lemma 20.24][AroraBarak07]. -/
theorem gcd_sub_one_proper_of_sq_modEq_one {N y : ℕ} (hsq : y ^ 2 ≡ 1 [MOD N])
    (hone : ¬ y ≡ 1 [MOD N]) (hneg : ¬ y + 1 ≡ 0 [MOD N]) :
    1 < Nat.gcd (y - 1) N ∧ Nat.gcd (y - 1) N < N := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have hN := one_lt_of_sq_modEq ((Nat.one_pow 2).symm ▸ hsq) hone
    simp [Nat.ModEq, Nat.mod_eq_of_lt hN] at hsq
  · exact gcd_sub_proper_of_sq_modEq hy ((Nat.one_pow 2).symm ▸ hsq) hone hneg

/-- **Nontrivial square root of `1` gives a proper factor (`gcd(y + 1, N)`)**: for any `N` and `y`,
if `y ^ 2 ≡ 1 [MOD N]`, `y ≢ 1 [MOD N]`, and `y + 1 ≢ 0 [MOD N]`, then `gcd(y + 1, N)` is a proper
factor of `N` [Arora–Barak, Lemma 20.24][AroraBarak07]. -/
theorem gcd_add_one_proper_of_sq_modEq_one {N y : ℕ} (hsq : y ^ 2 ≡ 1 [MOD N])
    (hone : ¬ y ≡ 1 [MOD N]) (hneg : ¬ y + 1 ≡ 0 [MOD N]) :
    1 < Nat.gcd (y + 1) N ∧ Nat.gcd (y + 1) N < N :=
  gcd_add_proper_of_sq_modEq ((Nat.one_pow 2).symm ▸ hsq) hone hneg

namespace RSADesc

/-- The factorization `(max p q, min p q)` of an RSA modulus is computed from `N` and `φ(N)`. -/
theorem factorOfTotient_eq (desc : RSADesc) :
    factorOfTotient desc.modulus desc.totient = (max desc.p desc.q, min desc.p desc.q) := by
  rcases le_total desc.q desc.p with h | h
  · simpa [max_eq_left h, min_eq_right h] using Cslib.Crypto.factorOfTotient_eq desc.hq.pos h
  · simpa [max_eq_right h, min_eq_left h, modulus, totient, mul_comm desc.p,
      mul_comm (desc.p - 1)] using Cslib.Crypto.factorOfTotient_eq desc.hp.pos h

/-- `e * d - 1` is a multiple of the order of every unit modulo `N`: `x ^ (e * d - 1) ≡ 1` for
every `x` coprime to `N`. -/
theorem pow_mul_sub_one_modEq_one (desc : RSADesc) {x : ℕ} (hx : Nat.Coprime x desc.modulus) :
    x ^ (desc.e * desc.d - 1) ≡ 1 [MOD desc.modulus] := by
  have hed_pos : 0 < desc.e * desc.d := Nat.pos_of_ne_zero fun h0 => by
    simpa [h0, Nat.ModEq, Nat.mod_eq_of_lt desc.totient_gt_one] using desc.hed
  refine Nat.ModEq.cancel_right_of_coprime hx.symm.gcd_eq_one ?_
  simpa only [← pow_succ, Nat.sub_add_cancel hed_pos, one_mul] using rsa_pow_mul_modEq desc x

/-- A square root `y` of `1` modulo an RSA modulus `N = p * q`, other than `±1`, gives a proper
factor `gcd(y - 1, N)` of `N`. -/
theorem gcd_sub_one_proper (desc : RSADesc) {y : ℕ} (hsq : y ^ 2 ≡ 1 [MOD desc.modulus])
    (hone : ¬ y ≡ 1 [MOD desc.modulus]) (hneg : ¬ y + 1 ≡ 0 [MOD desc.modulus]) :
    1 < Nat.gcd (y - 1) desc.modulus ∧ Nat.gcd (y - 1) desc.modulus < desc.modulus :=
  gcd_sub_one_proper_of_sq_modEq_one hsq hone hneg

/-- A square root `y` of `1` modulo an RSA modulus `N = p * q`, other than `±1`, gives a proper
factor `gcd(y + 1, N)` of `N`. -/
theorem gcd_add_one_proper (desc : RSADesc) {y : ℕ} (hsq : y ^ 2 ≡ 1 [MOD desc.modulus])
    (hone : ¬ y ≡ 1 [MOD desc.modulus]) (hneg : ¬ y + 1 ≡ 0 [MOD desc.modulus]) :
    1 < Nat.gcd (y + 1) desc.modulus ∧ Nat.gcd (y + 1) desc.modulus < desc.modulus :=
  gcd_add_one_proper_of_sq_modEq_one hsq hone hneg

end RSADesc

/-! ### Equivalence of computing `φ(N)` and factoring, and RSA-to-factoring reductions -/

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- `factorOfTotient` is computable in polynomial time on binary naturals. -/
@[local fun_prop]
theorem computableInPolyTime_factorOfTotient {α : Type} {enc : α ↪ List Bool} {N φ : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (hφ : ComputableInPolyTime φ enc encNat) :
    ComputableInPolyTime (fun x => factorOfTotient (N x) (φ x)) enc (encProd encNat encNat) := by
  simp only [factorOfTotient, sq]
  realize_ppt

/-- The Euler totient computation experiment ([KatzLindell2020], Section 9.2.5, Theorem 9.49;
locator not verified): sample `desc ← gen n`, run `T n desc.modulus`, and accept when `T` returns
`desc.totient = (desc.p - 1) * (desc.q - 1)`. -/
@[expose] noncomputable def totientGame (gen : RSAGen) (T : ℕ → ℕ → ProbComp ℕ) (n : ℕ) : Game := do
  let desc ← gen n
  let φ' ← ProbComp.eval (T n desc.modulus)
  return decide (φ' = desc.totient)

/-- The Euler totient hardness assumption for `gen`: every uniform PPT algorithm has negligible
probability of computing `φ(N) = (p - 1) * (q - 1)` from `N = p * q`. This assumption is novel to
this library: [KatzLindell2020], Section 9.2.5, Theorem 9.49 (locator not verified) shows that
computing `φ(N)` is equivalent to factoring `N` but states no separate assumption. It is equivalent
to `ModulusFactoringHard` for the modulus law of `gen` (`totientHard_iff_modulusFactoringHard`), so
it is exactly as plausible as factoring. Keys come from any law on `RSADesc`, which need not be
efficiently samplable. -/
@[expose] def TotientHard (gen : RSAGen) : Prop :=
  ∀ T : ℕ → ℕ → ProbComp ℕ,
    IsPPTOn (encProd encUnary encNat) encNat (fun input => T input.1 input.2) →
    Negligible (fun n => Game.succProbability (totientGame gen T n))

/-- Explicit PPT reduction from computing `φ(N)` to factoring `N` ([KatzLindell2020],
Theorem 9.49; locator not verified): run the factoring algorithm `F n N`, and if it returns a
nontrivial factorization `(a, b)` of `N`, output `(a - 1) * (b - 1)`. -/
@[expose] def factorToTotient (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n N : ℕ) : ProbComp ℕ := do
  let ab ← F n N
  return if 1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N then (ab.1 - 1) * (ab.2 - 1) else 0

/-- Explicit PPT reduction from factoring `N` to computing `φ(N)` ([KatzLindell2020],
Theorem 9.49; locator not verified): run the totient algorithm `T n N` to obtain `φ'` and output
`factorOfTotient N φ'`. -/
@[expose] def totientToFactor (T : ℕ → ℕ → ProbComp ℕ) (n N : ℕ) : ProbComp (ℕ × ℕ) := do
  let φ' ← T n N
  return factorOfTotient N φ'

/-- `factorToTotient F` is uniform PPT whenever `F` is uniform PPT. -/
theorem isPPTOn_factorToTotient {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => F input.1 input.2)) :
    IsPPTOn (encProd encUnary encNat) encNat (fun input => factorToTotient F input.1 input.2) := by
  realize_ppt [factorToTotient]

/-- `totientToFactor T` is uniform PPT whenever `T` is uniform PPT. -/
theorem isPPTOn_totientToFactor {T : ℕ → ℕ → ProbComp ℕ}
    (hT : IsPPTOn (encProd encUnary encNat) encNat (fun input => T input.1 input.2)) :
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => totientToFactor T input.1 input.2) := by
  realize_ppt [totientToFactor]

/-- `totientGame gen (factorToTotient F) n` equals `modulusFactoringGame` on the pushed-forward
RSA modulus distribution. -/
theorem totientGame_factorToTotient (gen : RSAGen) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    totientGame gen (factorToTotient F) n =
      modulusFactoringGame (fun k => (gen k).map RSADesc.modulus) F n := by
  simp only [totientGame, modulusFactoringGame, factorToTotient, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun desc => congrArg (PMF.bind _) (funext fun ⟨a, b⟩ => ?_))
  by_cases hfac : 1 < a ∧ 1 < b ∧ a * b = desc.modulus
  · rcases hfac with ⟨ha, hb, hab⟩
    rcases mul_eq_mul_primes_cases desc.hp desc.hq ha hb hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [ha, hb, hab, RSADesc.totient, mul_comm]
  · simp [hfac, (lt_trans zero_lt_one desc.totient_gt_one).ne]

/-- The success probability of `T` in `totientGame` is at most the factoring success probability of
`totientToFactor T`. -/
theorem succProbability_totientGame_le (gen : RSAGen) (T : ℕ → ℕ → ProbComp ℕ) (n : ℕ) :
    Game.succProbability (totientGame gen T n) ≤
      Game.succProbability
        (modulusFactoringGame (fun k => (gen k).map RSADesc.modulus) (totientToFactor T) n) := by
  simp only [totientGame, modulusFactoringGame, totientToFactor, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun desc _ =>
    Game.succProbability_bind_mono_on_support _ fun φ' _ => ?_
  rcases eq_or_ne φ' desc.totient with rfl | hφ
  · simp [Game.succProbability, desc.factorOfTotient_eq, lt_max_of_lt_left desc.hp.one_lt,
      lt_min desc.hp.one_lt desc.hq.one_lt, max_mul_min desc.p desc.q]
  · simp [Game.succProbability, hφ]

/-- If computing `φ(N)` is hard for `gen`, then factoring `N` is hard for
`(gen n).map RSADesc.modulus`. -/
theorem TotientHard.modulusFactoringHard {gen : RSAGen} (h : TotientHard gen) :
    ModulusFactoringHard (fun n => (gen n).map RSADesc.modulus) :=
  fun F hF => (h (factorToTotient F) (isPPTOn_factorToTotient hF)).congr
    fun n => congrArg Game.succProbability (totientGame_factorToTotient gen F n)

/-- If factoring `N` is hard for `(gen n).map RSADesc.modulus`, then computing `φ(N)` is hard for
`gen`. -/
theorem ModulusFactoringHard.totientHard {gen : RSAGen}
    (h : ModulusFactoringHard (fun n => (gen n).map RSADesc.modulus)) :
    TotientHard gen := fun T hT =>
  negligible_of_le (h (totientToFactor T) (isPPTOn_totientToFactor hT))
    (succProbability_totientGame_le gen T)

/-- After [KatzLindell2020], Theorem 9.49 (locator not verified): computing `φ(N)` from
`N = p * q` is polynomial-time equivalent to factoring `N`. -/
theorem totientHard_iff_modulusFactoringHard (gen : RSAGen) :
    TotientHard gen ↔ ModulusFactoringHard (fun n => (gen n).map RSADesc.modulus) :=
  ⟨TotientHard.modulusFactoringHard, ModulusFactoringHard.totientHard⟩

/-- The RSA private-exponent recovery experiment ([KatzLindell2020], Section 9.2.5, Theorem 9.50;
locator not verified): sample `desc ← gen n`, run `K n desc.publicKey`, and accept when `K` returns
an exponent `d'` with `desc.e * d' ≡ 1 [MOD desc.totient]`. -/
@[expose] noncomputable def rsaKeyRecoveryGame (gen : RSAGen) (K : ℕ → RSAPublicKey → ProbComp ℕ)
    (n : ℕ) : Game := do
  let desc ← gen n
  let d' ← ProbComp.eval (K n desc.publicKey)
  return decide (desc.e * d' % desc.totient = 1)

/-- The RSA private-exponent recovery hardness assumption for `gen`: every uniform PPT algorithm
given `(N, e)` has negligible probability of finding a valid private exponent `d'` with
`e * d' ≡ 1 [MOD φ(N)]`. This assumption is novel to this library: [KatzLindell2020],
Section 9.2.5, Theorem 9.50 (locator not verified) shows that computing `d` is as hard as factoring
`N` (a direction not formalized here) but states no separate assumption. It follows from
`RSAOneWay` (`RSAOneWay.rsaKeyRecoveryHard`), which makes it plausible, and implies `TotientHard`
(`RSAKeyRecoveryHard.totientHard`). Keys come from any law on `RSADesc`, which need not be
efficiently samplable. -/
@[expose] def RSAKeyRecoveryHard (gen : RSAGen) : Prop :=
  ∀ K : ℕ → RSAPublicKey → ProbComp ℕ,
    IsPPTOn (encProd encUnary encRSAPublicKey) encNat (fun input => K input.1 input.2) →
    Negligible (fun n => Game.succProbability (rsaKeyRecoveryGame gen K n))

/-- Explicit PPT reduction from RSA private-exponent recovery to computing `φ(N)`: given
`pk = (N, e)`, run `T n N` to obtain `φ'` and return the modular inverse
`BinaryGcd.modInv e φ'`. -/
@[expose] def totientToKeyRecovery (T : ℕ → ℕ → ProbComp ℕ) (n : ℕ) (pk : RSAPublicKey) :
    ProbComp ℕ := do
  let φ' ← T n pk.N
  return BinaryGcd.modInv pk.e φ'

/-- `totientToKeyRecovery T` is uniform PPT whenever `T` is uniform PPT. -/
theorem isPPTOn_totientToKeyRecovery {T : ℕ → ℕ → ProbComp ℕ}
    (hT : IsPPTOn (encProd encUnary encNat) encNat (fun input => T input.1 input.2)) :
    IsPPTOn (encProd encUnary encRSAPublicKey) encNat
      (fun input => totientToKeyRecovery T input.1 input.2) := by
  realize_ppt [totientToKeyRecovery]

/-- The success probability of `T` in `totientGame` is at most the key-recovery success probability
of `totientToKeyRecovery T`. -/
theorem succProbability_totientGame_le_rsaKeyRecoveryGame (gen : RSAGen)
    (T : ℕ → ℕ → ProbComp ℕ) (n : ℕ) :
    Game.succProbability (totientGame gen T n) ≤
      Game.succProbability (rsaKeyRecoveryGame gen (totientToKeyRecovery T) n) := by
  simp only [totientGame, rsaKeyRecoveryGame, totientToKeyRecovery, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun desc _ =>
    Game.succProbability_bind_mono_on_support _ fun φ' _ => ?_
  rcases eq_or_ne φ' desc.totient with rfl | hφ
  · have hmod := Eq.trans (BinaryGcd.mul_modInv_modEq_one
      (lt_trans zero_lt_one desc.totient_gt_one) desc.he) (Nat.mod_eq_of_lt desc.totient_gt_one)
    simp [Game.succProbability, hmod]
  · simp [Game.succProbability, hφ]

/-- If RSA private-exponent recovery is hard for `gen`, then computing `φ(N)` is hard for `gen`. -/
theorem RSAKeyRecoveryHard.totientHard {gen : RSAGen} (h : RSAKeyRecoveryHard gen) :
    TotientHard gen := fun T hT =>
  negligible_of_le (h (totientToKeyRecovery T) (isPPTOn_totientToKeyRecovery hT))
    (succProbability_totientGame_le_rsaKeyRecoveryGame gen T)

/-- If RSA private-exponent recovery is hard for `gen`, then factoring `N` is hard for
`(gen n).map RSADesc.modulus`. -/
theorem RSAKeyRecoveryHard.modulusFactoringHard {gen : RSAGen} (h : RSAKeyRecoveryHard gen) :
    ModulusFactoringHard (fun n => (gen n).map RSADesc.modulus) :=
  h.totientHard.modulusFactoringHard

/-- Explicit PPT reduction from RSA inversion to RSA private-exponent recovery: given `(n, pk, y)`,
run `K n pk` to obtain candidate private exponent `d'` and return `rsaInvert pk.N d' y`. -/
@[expose] def keyRecoveryToRSA (K : ℕ → RSAPublicKey → ProbComp ℕ) : RSAInverter :=
  fun n pk y => (fun d' => ⟨rsaInvert pk.N d' y, Nat.mod_lt _ y.pos⟩) <$> K n pk

/-- Explicit PPT reduction from RSA inversion to integer factoring: factor `pk.N`, compute `φ(N)`,
invert `pk.e` modulo `φ(N)` via `BinaryGcd.modInv`, and raise the challenge `y` to that exponent
modulo `pk.N`. -/
@[expose] def factorToRSA (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) : RSAInverter :=
  keyRecoveryToRSA (totientToKeyRecovery (factorToTotient F))

/-- `keyRecoveryToRSA K` is a PPT `RSAInverter` whenever `K` is uniform PPT. -/
theorem isPPT_keyRecoveryToRSA {K : ℕ → RSAPublicKey → ProbComp ℕ}
    (hK : IsPPTOn (encProd encUnary encRSAPublicKey) encNat (fun input => K input.1 input.2)) :
    (keyRecoveryToRSA K).IsPPT := by
  have hinv := computableInPolyTime_rsaInvert (enc := encProd encRSAInput encNat)
    (N := fun p : RSAInput × ℕ => p.1.publicKey.N) (d := Prod.snd) (y := fun p => p.1.challenge)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) fun p => p.1.challenge.pos
  simp only [RSAInverter.IsPPT, keyRecoveryToRSA, Functor.map_map]
  realize_ppt

/-- `factorToRSA F` is a PPT `RSAInverter` whenever `F` is uniform PPT. -/
theorem isPPT_factorToRSA {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => F input.1 input.2)) :
    (factorToRSA F).IsPPT :=
  isPPT_keyRecoveryToRSA (isPPTOn_totientToKeyRecovery (isPPTOn_factorToTotient hF))

/-- The key-recovery success probability of `K` is at most the RSA inversion success probability of
`keyRecoveryToRSA K`. -/
theorem succProbability_rsaKeyRecoveryGame_le (gen : RSAGen)
    (K : ℕ → RSAPublicKey → ProbComp ℕ) (n : ℕ) :
    Game.succProbability (rsaKeyRecoveryGame gen K n) ≤
      Game.succProbability (rsaInversionGame gen (keyRecoveryToRSA K) n) := by
  rw [rsaInversionGame_eq]
  simp only [rsaKeyRecoveryGame, keyRecoveryToRSA, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun desc _ =>
    (congrArg Game.succProbability
      (PMF.bind_const (PMF.uniformOfFintype (Fin desc.modulus)) _).symm).trans_le
      (Game.succProbability_bind_mono_on_support _ fun x _ =>
        Game.succProbability_bind_mono_on_support _ fun d' _ => ?_)
  by_cases hd' : desc.e * d' % desc.totient = 1
  · have hinv := rsaInvert_rsaEval
      { desc with d := d', hed := by rwa [Nat.ModEq, Nat.mod_eq_of_lt desc.totient_gt_one] } x.isLt
    simp [Game.succProbability, hd', hinv]
  · simp [Game.succProbability, hd']

/-- The factoring success probability of `F` is at most the RSA inversion success probability of
`factorToRSA F`. -/
theorem succProbability_modulusFactoringGame_le_rsaInversionGame (gen : RSAGen)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    Game.succProbability
        (modulusFactoringGame (fun k => (gen k).map RSADesc.modulus) F n) ≤
      Game.succProbability (rsaInversionGame gen (factorToRSA F) n) :=
  (congrArg Game.succProbability (totientGame_factorToTotient gen F n)).symm.trans_le
    ((succProbability_totientGame_le_rsaKeyRecoveryGame gen (factorToTotient F) n).trans
      (succProbability_rsaKeyRecoveryGame_le gen _ n))

/-- **RSA one-wayness implies private-exponent recovery hardness.** -/
theorem RSAOneWay.rsaKeyRecoveryHard {gen : RSAGen} (h : RSAOneWay gen) :
    RSAKeyRecoveryHard gen := fun K hK =>
  negligible_of_le (h (keyRecoveryToRSA K) (isPPT_keyRecoveryToRSA hK))
    (succProbability_rsaKeyRecoveryGame_le gen K)

/-- **RSA one-wayness implies Euler totient computation hardness.** -/
theorem RSAOneWay.totientHard {gen : RSAGen} (h : RSAOneWay gen) :
    TotientHard gen :=
  h.rsaKeyRecoveryHard.totientHard

/-- **RSA one-wayness implies integer factoring hardness** on `(gen n).map RSADesc.modulus`. -/
theorem RSAOneWay.modulusFactoringHard {gen : RSAGen} (h : RSAOneWay gen) :
    ModulusFactoringHard (fun n => (gen n).map RSADesc.modulus) :=
  h.totientHard.modulusFactoringHard

end Cslib.Crypto
