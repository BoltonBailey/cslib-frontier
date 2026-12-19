/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF
import Mathlib.Data.Nat.Prime.Basic

/-!
# The integer factoring experiment and assumption

The modulus-only integer factoring experiment `modulusFactoringGame` and hardness assumption
`ModulusFactoringHard` ([GoldwasserBellare2008], Section 2.3.4, p. 29; generator-parameterized
form in [HofheinzKiltzShoup2013], Section 3.1, Definition 3, p. 4), parameterized by an
arbitrary modulus distribution `modGen : ℕ → PMF ℕ`.

Also provides the shared challenge-input encoding `encModulusChallengeInput` (`(1^n, (N, y))`) used
by modulus-parameterized assumptions (`QuadraticResiduosityHard`, `DCR`, `RabinOneWay`) and their
reductions to integer factoring, together with the semiprime unique-factorization lemma
`mul_eq_mul_primes_cases`.

## Main definitions

* `Cslib.Crypto.CompositeFactoringHard`: factoring hardness with composite support;
  the first concrete reduction consumer is tracked in [#17934](https://github.com/cslib-community/cslib-frontier/issues/17934).
* `Cslib.Crypto.encModulusChallengeInput`: canonical encoding `(1^n, (N, y))` of a unary security
  parameter `n`, binary modulus `N`, and binary challenge element `y`.
* `Cslib.Crypto.modulusFactoringGame`, `Cslib.Crypto.ModulusFactoringHard`: the integer factoring
  experiment and assumption for a modulus distribution family `modGen : ℕ → PMF ℕ`.

## Main results

* `Cslib.Crypto.ModulusFactoringHard.congr`: transfers `ModulusFactoringHard` along pointwise
  equality of modulus distributions.
* `Cslib.Crypto.mul_eq_mul_primes_cases`: every nontrivial factorization `a * b = p * q` of a
  product of two primes `p` and `q` permutes `(p, q)`.

## References

* [S. Goldwasser, M. Bellare, *Lecture Notes on Cryptography*][GoldwasserBellare2008],
  Section 2.3.4, p. 29 (Factoring Assumption) and Appendix B.2, p. 252 (uniform strict PTM
  adversaries).
* [D. Hofheinz, E. Kiltz, V. Shoup, *Practical Chosen Ciphertext Secure Encryption from
  Factoring*][HofheinzKiltzShoup2013], Section 2.1, p. 3 (uniform strict PPT) and Section 3.1,
  Definition 3, p. 4 (generator-parameterized Factoring assumption, author full version).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], context only:
  Section 9.2.3 title ("The Factoring Assumption", p. 331) confirmed from the 3rd-edition TOC;
  numbered Definition 9.45 locator not verified against the closed-access body text.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], context
  only: the book states no factoring experiment or assumption. Section 16.4, p. 696 (Analyzing the
  factoring and RSA assumptions), and the remark in Section 10.3, p. 404, that RSA can be one-way
  only if factoring is hard.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- Canonical input encoding `(1^n, (N, y))` for a security parameter `n` in unary and a modulus
`N` and challenge element `y` in binary. -/
abbrev encModulusChallengeInput : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encNat encNat)

/-- The modulus-only integer factoring experiment ([GoldwasserBellare2008], Section 2.3.4, p. 29;
[HofheinzKiltzShoup2013], Section 3.1, Definition 3, p. 4): sample `N ← modGen n`, run `A n N`,
and accept when `A` returns a nontrivial factorization `1 < a`, `1 < b`, `a * b = N`. -/
noncomputable def modulusFactoringGame (modGen : ℕ → PMF ℕ) (A : ℕ → ℕ → ProbComp (ℕ × ℕ))
    (n : ℕ) : Game := do
  let N ← modGen n
  let ab ← ProbComp.eval (A n N)
  return decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N)

/-- The integer factoring assumption for a modulus distribution family `modGen : ℕ → PMF ℕ`
([GoldwasserBellare2008], Section 2.3.4, p. 29; generator-parameterized form in
[HofheinzKiltzShoup2013], Section 3.1, Definition 3, p. 4): every uniform strict PPT factoring
algorithm (given `(1^n, N)`) succeeds with negligible probability. In place of uniform equal-length
semiprimes `H_k` or a PPT generator `IGen`, `modGen` is any law on `ℕ`, which need not be
efficiently samplable or supported on products of two primes. -/
def ModulusFactoringHard (modGen : ℕ → PMF ℕ) : Prop :=
  ∀ A : ℕ → ℕ → ProbComp (ℕ × ℕ),
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => A input.1 input.2) →
    Negligible (fun n => Game.succProbability (modulusFactoringGame modGen A n))

/-- A distributional factoring assumption with an actual factorization at every supported
modulus. This assumption is novel to this library and strengthens the standard
`ModulusFactoringHard` interface. It agrees with that standard assumption on generators supported
on composite moduli with nontrivial factors, including the usual growing semiprime and Blum
generators, making it plausible wherever standard factoring hardness is plausible. The underlying
predicate remains useful for transfers between laws. -/
def CompositeFactoringHard (modGen : ℕ → PMF ℕ) : Prop :=
  (∀ n, ∀ N ∈ (modGen n).support, ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = N) ∧
    ModulusFactoringHard modGen

/-- Transfer `ModulusFactoringHard` along pointwise equality of modulus distributions. -/
theorem ModulusFactoringHard.congr {modGen₁ modGen₂ : ℕ → PMF ℕ}
    (h : ModulusFactoringHard modGen₁) (heq : ∀ n, modGen₁ n = modGen₂ n) :
    ModulusFactoringHard modGen₂ := by
  intro A hA
  refine (h A hA).congr fun n => ?_
  simp [modulusFactoringGame, heq n]

/-- Every nontrivial factorization `a * b = p * q` of a product of two primes `p` and `q`
permutes `(p, q)`. -/
theorem mul_eq_mul_primes_cases {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 1 < a) (hb : 1 < b) (hab : a * b = p * q) :
    (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  have hdvd : a ∣ p * q := ⟨b, hab.symm⟩
  by_cases hpa : p ∣ a
  · rcases hpa with ⟨k, rfl⟩
    have hkb : k * b = q := by
      have : p * (k * b) = p * q := by rw [← mul_assoc]; exact hab
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    rcases (Nat.dvd_prime hq).mp ⟨b, hkb.symm⟩ with rfl | hk
    · left; exact ⟨mul_one p, by simpa using hkb⟩
    · rw [hk] at hkb
      have hb1 : b = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa using hkb)
      omega
  · have haq : a ∣ q := (hp.coprime_iff_not_dvd.mpr hpa).symm.dvd_of_dvd_mul_left hdvd
    rcases (Nat.dvd_prime hq).mp haq with rfl | rfl
    · exact absurd ha (by omega)
    · right
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq.pos (by rw [hab, mul_comm])⟩

end Cslib.Crypto
