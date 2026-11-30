/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CompositeResiduosity.Finite
public import CslibFrontier.Crypto.Computational.TwoStage
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.FieldTheory.Finite.Basic

/-!
# Fixed-modulus Paillier model and concrete CPA-to-DCR step

Fix a positive modulus `N`. This module formalizes the fixed-modulus typed model of Paillier
encryption (after [KatzLindell2020], Construction 15.11), which encrypts a message `m : ZMod N` as
the unit `(1 + N) ^ m * r ^ N` of `ZMod (N ^ 2)` for an exactly uniform unit `r` modulo `N`,
together with its fixed-modulus concrete CPA-to-DCR advantage step. These are fixed-instance
algebraic and distributional steps, not asymptotic scheme theorems: there are no word encodings,
security parameter, key generation or running-time bounds here. The word-encoded strict-PPT scheme
is in `CslibFrontier.Crypto.Computational.Paillier` and its asymptotic IND-CPA theorem under `DCR`
([KatzLindell2020], Theorem 15.13, parameterized by a modulus generator; certified generator
instantiation tracked in #5293) is `Cslib.Crypto.Paillier.DCR.indcpaOn_paillier` in
`CslibFrontier.Crypto.Computational.Paillier.Security`.

Decryption raises the ciphertext to the power `t = φ(N)`, reads off `m * t` with
`Paillier.logOneAdd`, and multiplies by `t⁻¹` modulo `N`. It is correct whenever
`gcd(N, φ(N)) = 1`.

At a fixed modulus with exact uniform-unit randomness, both conditions of [KatzLindell2020],
Definition 15.14 hold: the product of ciphertexts decrypts to the sum of the messages, and
multiplying a ciphertext of `m₁` by a fresh encryption of `m₂` has the exact distribution of a
fresh encryption of `m₁ + m₂`. The word-level scheme in
`CslibFrontier.Crypto.Computational.Paillier` satisfies only the first condition on the nose,
because its randomness is dyadic; `CslibFrontier.Crypto.Computational.Paillier.Statistical` uses
the exact fixed-modulus law here to bound that word scheme's statistical error.

For chosen-plaintext security, `paillierCPAAdvantage_le_dcrAdvantage` gives the fixed-modulus
distributional step after the proof of [KatzLindell2020], Theorem 15.13 (not the asymptotic
IND-CPA theorem): the typed reduction `paillierToDCR N A b` runs the fixed-modulus CPA experiment
for challenge bit `b` with the DCR challenge `y` in place of `r ^ N`. A real DCR challenge gives
the CPA experiment, and a uniform challenge hides the message
(`eval_dcrRandomExperiment_paillierToDCR`, reused in `Paillier.Security`), so the fixed-modulus CPA
advantage is at most the sum of the two fixed-modulus DCR advantages, with no hardness assumption
or PPT bound applied here.

## Main definitions

* `Cslib.Crypto.paillierEncrypt`, `Cslib.Crypto.paillierDecrypt`: the typed model at fixed modulus
  `N`.
* `Cslib.Crypto.paillierCPAExperiment`, `Cslib.Crypto.paillierCPAAdvantage`: the fixed-modulus
  left-or-right chosen-plaintext experiment against a two-stage adversary, and its advantage.
* `Cslib.Crypto.paillierToDCR`: the fixed-modulus typed reduction from the Paillier CPA experiment
  to the DCR experiment.

## Main results

* `Cslib.Crypto.paillierDecrypt_of_mem_support`: fixed-modulus correctness for `paillierEncrypt`.
* `Cslib.Crypto.paillierDecrypt_mul`: fixed-modulus decryption of a ciphertext product (after
  [KatzLindell2020], Definition 15.14, first condition).
* `Cslib.Crypto.eval_mul_paillierEncrypt`, `Cslib.Crypto.eval_paillierEncrypt_mul_paillierEncrypt`:
  fixed-modulus exact rerandomization under uniform-unit randomness (a fixed-instance step after
  [KatzLindell2020], Definition 15.14, second condition; see `Paillier.Statistical` for the word
  scheme).
* `Cslib.Crypto.paillierCPAAdvantage_le_dcrAdvantage`: fixed-modulus concrete CPA-to-DCR advantage
  step after the proof of [KatzLindell2020], Theorem 15.13 (not the asymptotic IND-CPA theorem; see
  `Cslib.Crypto.Paillier.DCR.indcpaOn_paillier` in
  `CslibFrontier.Crypto.Computational.Paillier.Security`).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Construction 15.11, Theorem 15.13 and Definition 15.14.
-/

public section

namespace Cslib.Crypto

open Probability Paillier
open scoped NNReal

variable (N : ℕ) [NeZero N]

/-! ### The fixed-modulus typed model -/

/-- Typed Paillier encryption at a fixed modulus `N` (after [KatzLindell2020], Construction 15.11):
draw an exactly uniform unit `r` modulo `N` and output `(1 + N) ^ m * r ^ N`. -/
@[expose] noncomputable def paillierEncrypt (m : ZMod N) : ProbComp (ZMod (N ^ 2))ˣ := do
  let r ← ProbComp.uniform (ZMod N)ˣ
  return oneAddPowHom N (.ofAdd m) * powSelfHom N r

/-- Typed Paillier decryption at a fixed modulus `N` with secret exponent `t` (after
[KatzLindell2020], Construction 15.11): `L(c ^ t) * t⁻¹ mod N`, where `L = logOneAdd N`. The secret
key is `t = φ(N)`. -/
@[expose] def paillierDecrypt (t : ℕ) (c : (ZMod (N ^ 2))ˣ) : ZMod N :=
  logOneAdd N ↑(c ^ t) * (t : ZMod N)⁻¹

variable {N}

/-- At a fixed modulus `N`, decryption with `φ(N)` inverts `(a, r) ↦ (1 + N) ^ a * r ^ N` in its
first argument: raising to `φ(N)` removes `r ^ N` and multiplies the exponent by `φ(N)`, which is
invertible modulo `N`. -/
theorem paillierDecrypt_oneAddPowHom_mul (hcop : N.Coprime N.totient)
    (a : Multiplicative (ZMod N)) (r : (ZMod N)ˣ) :
    paillierDecrypt N N.totient (oneAddPowHom N a * powSelfHom N r) = Multiplicative.toAdd a := by
  rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)).eq_or_lt with h | hN
  · subst h
    have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.2 rfl
    exact Subsingleton.elim _ _
  have hr : powSelfHom N r ^ N.totient = 1 := by
    rw [← map_pow, ZMod.pow_totient, map_one]
  rw [paillierDecrypt, mul_pow, hr, mul_one, ← map_pow, logOneAdd_oneAddPowHom hN, toAdd_pow,
    nsmul_eq_mul, mul_right_comm, ZMod.coe_mul_inv_eq_one _ hcop.symm, one_mul]

/-- At a fixed modulus `N`, the encryptions of `m` under `paillierEncrypt` are the units
`(1 + N) ^ m * r ^ N` for units `r` modulo `N`. -/
theorem mem_support_paillierEncrypt {m : ZMod N} {c : (ZMod (N ^ 2))ˣ} :
    c ∈ (ProbComp.eval (paillierEncrypt N m)).support ↔
      ∃ r : (ZMod N)ˣ, c = oneAddPowHom N (.ofAdd m) * powSelfHom N r := by
  simp only [paillierEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and,
    PMF.mem_support_pure_iff]

/-- Fixed-modulus correctness for the typed model (after [KatzLindell2020], Construction 15.11; see
`Cslib.Crypto.Paillier.decrypt_encrypt` in `CslibFrontier.Crypto.Computational.Paillier` for the
word-encoded scheme): at a fixed modulus `N`, when `gcd(N, φ(N)) = 1`, every encryption of `m` in
the support of `paillierEncrypt N m` decrypts to `m` with secret key `φ(N)`. -/
theorem paillierDecrypt_of_mem_support (hcop : N.Coprime N.totient) {m : ZMod N}
    {c : (ZMod (N ^ 2))ˣ} (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) :
    paillierDecrypt N N.totient c = m := by
  obtain ⟨r, rfl⟩ := mem_support_paillierEncrypt.1 hc
  exact paillierDecrypt_oneAddPowHom_mul hcop _ r

/-- Fixed-modulus additive homomorphism, first condition (after [KatzLindell2020], Definition 15.14;
see `Cslib.Crypto.Paillier.decrypt_addCiphertexts` in `CslibFrontier.Crypto.Computational.Paillier`
for the word-encoded scheme): at a fixed modulus `N`, when `gcd(N, φ(N)) = 1`, the product of an
encryption of `m₁` and an encryption of `m₂` decrypts to `m₁ + m₂`. -/
theorem paillierDecrypt_mul (hcop : N.Coprime N.totient) {m₁ m₂ : ZMod N}
    {c₁ c₂ : (ZMod (N ^ 2))ˣ} (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncrypt N m₁)).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (paillierEncrypt N m₂)).support) :
    paillierDecrypt N N.totient (c₁ * c₂) = m₁ + m₂ := by
  obtain ⟨r₁, rfl⟩ := mem_support_paillierEncrypt.1 hc₁
  obtain ⟨r₂, rfl⟩ := mem_support_paillierEncrypt.1 hc₂
  rw [mul_mul_mul_comm, ← map_mul (oneAddPowHom N), ← map_mul (powSelfHom N),
    paillierDecrypt_oneAddPowHom_mul hcop]
  rfl

/-- Fixed-modulus exact rerandomization (a fixed-instance ideal-randomness step after the second
condition of [KatzLindell2020], Definition 15.14, not a theorem for a PPT word-encoded scheme): at
a fixed modulus `N` with exact uniform-unit randomness, multiplying any encryption `c₁` of `m₁` by
a fresh encryption of `m₂` has the exact distribution of a fresh encryption of `m₁ + m₂`, since if
`c₁ = (1 + N) ^ m₁ * r₁ ^ N` then `r₁ * r` is again uniform. The word-encoded dyadic scheme in
`CslibFrontier.Crypto.Computational.Paillier` satisfies this condition only statistically (see
`Cslib.Crypto.Paillier.closeTo_addCiphertexts_encrypt` in
`CslibFrontier.Crypto.Computational.Paillier.Statistical`). -/
theorem eval_mul_paillierEncrypt {m₁ : ZMod N} {c₁ : (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncrypt N m₁)).support) (m₂ : ZMod N) :
    (ProbComp.eval (paillierEncrypt N m₂)).map (c₁ * ·) =
      ProbComp.eval (paillierEncrypt N (m₁ + m₂)) := by
  obtain ⟨r₁, rfl⟩ := mem_support_paillierEncrypt.1 hc₁
  simp only [paillierEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  relabel_uniform (Equiv.mulLeft r₁) with r
  simp only [Equiv.coe_mulLeft, ofAdd_add, map_mul]
  rw [mul_mul_mul_comm]

/-- Fixed-modulus exact rerandomization for two independent encryptions (a fixed-instance
ideal-randomness step after [KatzLindell2020], Definition 15.14; see
`Cslib.Crypto.Paillier.closeTo_addCiphertexts` in
`CslibFrontier.Crypto.Computational.Paillier.Statistical` for the word-encoded scheme): at a fixed
modulus `N` with exact uniform-unit randomness, the product of two independent encryptions of `m₁`
and `m₂` has the exact distribution of an encryption of `m₁ + m₂`. -/
theorem eval_paillierEncrypt_mul_paillierEncrypt (m₁ m₂ : ZMod N) :
    ProbComp.eval (do
        let c₁ ← paillierEncrypt N m₁
        let c₂ ← paillierEncrypt N m₂
        return c₁ * c₂) =
      ProbComp.eval (paillierEncrypt N (m₁ + m₂)) := by
  have h : ∀ c₁ ∈ (ProbComp.eval (paillierEncrypt N m₁)).support,
      ProbComp.eval (do let c₂ ← paillierEncrypt N m₂; return c₁ * c₂) =
        ProbComp.eval (paillierEncrypt N (m₁ + m₂)) := fun c₁ hc₁ => by
    rw [← eval_mul_paillierEncrypt hc₁ m₂, ProbComp.eval_bind]
    exact PMF.bind_pure_comp _ _
  rw [ProbComp.eval_bind, Cslib.Probability.PMF.bind_congr_on_support _ _ _ h, PMF.bind_const]

/-! ### Fixed-modulus chosen-plaintext reduction step -/

variable (N)

/-- The fixed-modulus left-or-right chosen-plaintext experiment for the typed Paillier model at
modulus `N` (a fixed-instance step toward [KatzLindell2020], Theorem 15.13): the adversary receives
`N`, chooses two messages in `ZMod N`, and guesses the challenge bit `b` from a typed encryption of
the selected message. Every pair of messages is admissible, and running time is not tracked. -/
@[expose] noncomputable def paillierCPAExperiment {σ : Type}
    (A : TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool σ) (b : Bool) : Experiment :=
  lrExperiment (fun _ _ _ => true) (fun _ m => paillierEncrypt N m) A b N

/-- The fixed-modulus chosen-plaintext advantage of `A` against `paillierCPAExperiment N` (with
running time untracked). -/
@[expose] noncomputable def paillierCPAAdvantage {σ : Type}
    (A : TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool σ) : ℝ≥0 :=
  Experiment.advantage (paillierCPAExperiment N A false) (paillierCPAExperiment N A true)

/-- The fixed-modulus typed reduction from the Paillier CPA experiment to the DCR experiment (a
step after the proof of [KatzLindell2020], Theorem 15.13, with running time untracked here and
certified at the word level via `Cslib.Crypto.Paillier.dcrDistinguisher` in
`CslibFrontier.Crypto.Computational.Paillier.Security`): on challenge `y`, run the fixed-modulus
chosen-plaintext experiment for bit `b`, encrypting `m` as `(1 + N) ^ m * y`. -/
@[expose] noncomputable def paillierToDCR {σ : Type}
    (A : TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool σ) (b : Bool)
    (y : (ZMod (N ^ 2))ˣ) : Experiment :=
  lrExperiment (fun _ _ _ => true) (fun _ m => pure (oneAddPowHom N (.ofAdd m) * y)) A b N

variable {N}

/-- Fixed-modulus real-world step (in the proof of [KatzLindell2020], Theorem 15.13): at modulus
`N`, a real DCR challenge gives `paillierToDCR N A b` the distribution of
`paillierCPAExperiment N A b`. -/
theorem eval_dcrRealExperiment_paillierToDCR {σ : Type}
    (A : TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool σ) (b : Bool) :
    ProbComp.eval (dcrRealExperiment N (paillierToDCR N A b)) =
      ProbComp.eval (paillierCPAExperiment N A b) := by
  simp only [eval_dcrRealExperiment, paillierToDCR, paillierCPAExperiment,
    eval_lrExperiment, ite_true, paillierEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.pure_bind]
  rw [PMF.bind_comm]
  simp only [PMF.bind_bind, PMF.pure_bind]

/-- Fixed-modulus random-world step (in the proof of [KatzLindell2020], Theorem 15.13): at modulus
`N`, a uniform DCR challenge hides the message—multiplying the uniform unit by `(1 + N) ^ m` leaves
it uniform—so `dcrRandomExperiment N (paillierToDCR N A b)` does not depend on `b`. -/
theorem eval_dcrRandomExperiment_paillierToDCR {σ : Type}
    (A : TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool σ) (b b' : Bool) :
    ProbComp.eval (dcrRandomExperiment N (paillierToDCR N A b)) =
      ProbComp.eval (dcrRandomExperiment N (paillierToDCR N A b')) := by
  have key : ∀ b : Bool, ProbComp.eval (dcrRandomExperiment N (paillierToDCR N A b)) =
      (ProbComp.eval (A.choose N)).bind fun p =>
        (PMF.uniformOfFintype (ZMod (N ^ 2))ˣ).bind fun y => ProbComp.eval (A.guess p.2 y) := by
    intro b
    simp only [dcrRandomExperiment, paillierToDCR, eval_lrExperiment, ite_true,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind]
    rw [PMF.bind_comm]
    congr 1 with p : 1
    relabel_uniform (Equiv.mulLeft (oneAddPowHom N (.ofAdd (p.1.select b))))
  rw [key, key]

/-- Fixed-modulus concrete CPA-to-DCR advantage bound (a distributional step after the proof of
[KatzLindell2020], Theorem 15.13, not the asymptotic IND-CPA theorem; see
`Cslib.Crypto.Paillier.DCR.indcpaOn_paillier` in
`CslibFrontier.Crypto.Computational.Paillier.Security` for the asymptotic word-level theorem, with
certified modulus generation tracked in #5293): at a fixed modulus `N`, with exact uniform-unit
randomness, no DCR assumption applied, and running time untracked, the chosen-plaintext advantage
of `A` is at most the sum of the fixed-modulus DCR advantages of `paillierToDCR N A false` and
`paillierToDCR N A true`. -/
theorem paillierCPAAdvantage_le_dcrAdvantage {σ : Type}
    (A : TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool σ) :
    paillierCPAAdvantage N A ≤
      dcrAdvantage N (paillierToDCR N A false) + dcrAdvantage N (paillierToDCR N A true) := by
  simp only [paillierCPAAdvantage, dcrAdvantage, Experiment.advantage,
    ← eval_dcrRealExperiment_paillierToDCR,
    eval_dcrRandomExperiment_paillierToDCR A true false]
  refine (Game.advantage_triangle _
    (ProbComp.eval (dcrRandomExperiment N (paillierToDCR N A false))) _).trans_eq ?_
  rw [Game.advantage_comm _ (ProbComp.eval (dcrRealExperiment N (paillierToDCR N A true)))]

end Cslib.Crypto
