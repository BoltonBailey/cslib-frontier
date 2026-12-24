/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.BitString
public import Cslib.Foundations.Data.BitString
import CslibFrontier.Computability.Complexity.Problems.ModularSquareRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.RealizePPT

/-!
# Equivalence of Rabin inversion and integer factoring for Blum moduli

The Rabin squaring function `x ↦ x ^ 2 % N` over Blum moduli `N = p * q` (`p ≠ q` primes with
`p ≡ q ≡ 3 [MOD 4]`), the integer factoring assumption `FactoringHard`, the Rabin one-wayness
assumption `RabinOneWay`, the polynomial-time equivalence `RabinOneWay gen ↔ FactoringHard gen`,
and the Blum-modulus transfer `FactoringHard.of_modulusFactoringHard` and
`QuadraticResiduosityHard.factoringHard`.

## Main definitions

* `Cslib.Crypto.BlumDesc`, `Cslib.Crypto.BlumGen`: Blum modulus parameters and generators.
* `Cslib.Crypto.rabinEval`: Rabin squaring `x ^ 2 % N`.
* `Cslib.Crypto.factoringGame`, `Cslib.Crypto.FactoringHard`: the Blum-generator integer factoring
  experiment and assumption.
* `Cslib.Crypto.rabinInversionGame`, `Cslib.Crypto.RabinOneWay`: the Rabin modular square-root
  experiment and assumption.
* `Cslib.Crypto.rabinToFactor`, `Cslib.Crypto.factorToRabin`: explicit PPT reductions between
  Rabin inversion and factoring.

## Main results

* `Cslib.Crypto.factoringHard_iff_modulusFactoringHard`,
  `Cslib.Crypto.FactoringHard.of_modulusFactoringHard`: `FactoringHard gen` is
  `ModulusFactoringHard` on the pushed-forward Blum modulus distribution.
* `Cslib.Crypto.rabinOneWay_of_factoringHard`: if factoring is hard for `gen`, then Rabin
  squaring is one-way for `gen`.
* `Cslib.Crypto.factoringHard_of_rabinOneWay`: if Rabin squaring is one-way for `gen`, then
  factoring is hard for `gen`.
* `Cslib.Crypto.rabinOneWay_iff_factoringHard`: `RabinOneWay gen ↔ FactoringHard gen`.
* `Cslib.Crypto.QuadraticResiduosityHard.factoringHard`: quadratic residuosity hardness implies
  `FactoringHard` for any Blum generator with the same modulus distribution.

## Implementation notes

To execute natively inside `ProbComp` without an exact uniform sampler over `(ZMod N)ˣ` or
modular rejection-sampling error, `rabinInversionGame` and `rabinToFactor` use an original
dyadic all-residue sampling variant: they draw a uniform `2 * N.bits.length`-bit word `r`
(`x = ofBits r < 2^(2 * bits(N))` with `N^2 ≤ 2^(2 * bits(N))`) and evaluate
`rabinEval N x = x^2 % N`. In `rabinToFactor`, if `1 < gcd(x, N) < N` the reduction factors
`N` immediately; otherwise it queries the Rabin inverter `A` on `(N, x^2 % N)` and returns
`(gcd(x + x', N), N / gcd(x + x', N))`. Partitioning `Fin (2^L)` into nontrivial-gcd draws,
multiples of `N`, and 4-to-1 unit fibers (where at least `2k` of the at most `4(k + 1)`
preimages in `Fin (2^L)` fall in the two mixed-sign CRT classes, equal to `x'` modulo one prime
and `-x'` modulo the other, for `k = 2^L / N ≥ N ≥ 21`) yields the concrete factor-`3` reduction
bound `succProbability_rabinInversionGame_le`:
`Game.succProbability (rabinInversionGame gen A n) ≤`
`3 * Game.succProbability (factoringGame gen (rabinToFactor A) n)`.
Both `FactoringHard` and `RabinOneWay` are parameterized by an arbitrary generator family
`gen : BlumGen := ℕ → PMF BlumDesc` (without bundling efficient Blum-modulus sampling or
bit-length bounds in `n`) and quantify over uniform native strict-PPT algorithms (`IsPPTOn`)
charging the full binary-encoded inputs and sampled/callback outputs uniformly before `n`.

## References

* [D. Hofheinz, E. Kiltz, V. Shoup, *Practical Chosen Ciphertext Secure Encryption from
  Factoring*][HofheinzKiltzShoup2013], Section 2.1, p. 3 (uniform strict PPT), Section 3.1,
  Definition 3, p. 4 (generator-parameterized Factoring assumption over Blum integers), and
  Section 6, pp. 10–11 (arbitrary Blum integers; author full version).
* [S. Goldwasser, M. Bellare, *Lecture Notes on Cryptography*][GoldwasserBellare2008],
  Section 2.2.4, Definition 2.12, p. 20 (strong one-way function collections), Section 2.3.4,
  p. 29 (Factoring Assumption), Definition 2.36 and Theorem 2.38, pp. 29–31 (`RABIN = {SQUARE_n}`
  one-wayness), Section 2.3.5, Definition 2.45 and Theorem 2.47, pp. 32–33 (Blum–Williams index
  set `J` and squaring permutation on `Q_n`), and Appendix B.2, p. 252 (uniform strict PTM
  adversaries).
* [M. O. Rabin, *Digitalized Signatures and Public-Key Functions as Intractable as
  Factorization*][Rabin1979], MIT/LCS/TR-212, Section 1, Definition 1, p. 5; Section 2, eq. (2),
  p. 7; Section 4, eq. (5) and Theorems 1–2, pp. 11–14 (fixed-modulus equivalence of modular
  square roots and factoring).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], context only:
  Section 9.2.3, Section 15.4, and Sections 15.5.1–15.5.2 (section titles confirmed from the
  3rd-edition TOC; numbered items Definition 9.45, Lemma 15.35, Theorem 15.36, Proposition 15.37,
  and Theorem 15.38 locators not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], context
  only: Exercise 16.9(a), p. 709 (a square-root oracle factors `n`), and Appendix A.2.3, p. 1097
  (Quadratic residues).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Blum modulus parameters `(p, q)` with distinct primes `p ≠ q` satisfying
`p ≡ q ≡ 3 [MOD 4]`. -/
@[ext]
structure BlumDesc where
  /-- First Blum prime factor. -/
  p : ℕ
  /-- Second Blum prime factor. -/
  q : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Distinctness of `p` and `q`. -/
  hpq : p ≠ q
  /-- `p ≡ 3 [MOD 4]`. -/
  hp3 : p % 4 = 3
  /-- `q ≡ 3 [MOD 4]`. -/
  hq3 : q % 4 = 3
  deriving DecidableEq

namespace BlumDesc

/-- The Blum modulus `N = p * q`. -/
abbrev modulus (desc : BlumDesc) : ℕ := desc.p * desc.q

/-- The Blum modulus is positive. -/
theorem modulus_pos (desc : BlumDesc) : 0 < desc.modulus :=
  Nat.mul_pos desc.hp.pos desc.hq.pos

/-- Every Blum prime is at least `3`. -/
theorem three_le_p (desc : BlumDesc) : 3 ≤ desc.p := by
  grind [desc.hp.two_le, desc.hp3]

/-- Every Blum prime is at least `3`. -/
theorem three_le_q (desc : BlumDesc) : 3 ≤ desc.q := by
  grind [desc.hq.two_le, desc.hq3]

/-- Every Blum modulus is at least `21`. -/
theorem twentyOne_le_modulus (desc : BlumDesc) : 21 ≤ desc.modulus := by
  have h : 7 ≤ desc.p ∨ 7 ≤ desc.q := by
    grind [desc.three_le_p, desc.three_le_q, desc.hpq, desc.hp3, desc.hq3]
  rcases h with h | h <;> nlinarith [desc.three_le_p, desc.three_le_q]

/-- View a Blum modulus descriptor as a `ModulusDesc`. -/
@[expose]
def toModulusDesc (desc : BlumDesc) : ModulusDesc where
  p := desc.p
  q := desc.q
  prime_p := desc.hp
  prime_q := desc.hq
  ne_pq := desc.hpq
  two_lt_p := by have := desc.three_le_p; omega
  two_lt_q := by have := desc.three_le_q; omega

end BlumDesc

@[simp]
theorem BlumDesc.toModulusDesc_modulus (desc : BlumDesc) :
    desc.toModulusDesc.modulus = desc.modulus :=
  rfl

/-- A Blum modulus generator indexed by the security parameter `n`. -/
abbrev BlumGen := ℕ → PMF BlumDesc

/-- Rabin squaring function: `x ^ 2 % N`. -/
@[expose]
def rabinEval (N x : ℕ) : ℕ := x ^ 2 % N

/-- Rabin squaring `(N, x) ↦ x ^ 2 % N` is computable in polynomial time whenever `N` and `x` are
computable in polynomial time. -/
theorem computableInPolyTime_rabinEval {α : Type} {enc : α ↪ List Bool} {N x : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => rabinEval (N a) (x a)) enc encNat := by
  simpa only [rabinEval, pow_two] using ComputableInPolyTime.binary_mod' (by fun_prop) hN

/-- The integer factoring experiment: sample `desc ← gen n`, run `A n N`, and accept when `A`
returns a nontrivial factorization `1 < a`, `1 < b`, `a * b = N`. -/
@[expose]
noncomputable def factoringGame (gen : BlumGen) (A : ℕ → ℕ → ProbComp (ℕ × ℕ))
    (n : ℕ) : Game := do
  let desc ← gen n
  let ab ← ProbComp.eval (A n desc.modulus)
  return decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = desc.modulus)

/-- The integer factoring assumption for a Blum modulus generator `gen`
([HofheinzKiltzShoup2013], Section 3.1, Definition 3, p. 4, and Section 6, pp. 10–11, of the author
full version; see also [GoldwasserBellare2008], Section 2.3.4, p. 29, and Section 2.3.5,
Definition 2.45, p. 32): every uniform strict PPT factoring algorithm (given `(1^n, N)`) succeeds
with negligible probability, where `gen : BlumGen` is an arbitrary law on `BlumDesc` (not required
to be PPT, equal-length, or restricted to safe primes). -/
@[expose]
def FactoringHard (gen : BlumGen) : Prop :=
  ∀ A : ℕ → ℕ → ProbComp (ℕ × ℕ),
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => A input.1 input.2) →
    Negligible (fun n => Game.succProbability (factoringGame gen A n))

/-- `factoringGame gen A n` is `modulusFactoringGame` on the pushed-forward Blum modulus
distribution `(gen n).map BlumDesc.modulus`. -/
@[simp]
theorem factoringGame_eq_modulusFactoringGame (gen : BlumGen) (A : ℕ → ℕ → ProbComp (ℕ × ℕ))
    (n : ℕ) :
    factoringGame gen A n =
      modulusFactoringGame (fun k => (gen k).map BlumDesc.modulus) A n := by
  simp [factoringGame, modulusFactoringGame, Bind.bind, PMF.bind_map, Function.comp_def]

/-- `FactoringHard gen` is equivalent to `ModulusFactoringHard` on the pushed-forward Blum modulus
distribution. -/
theorem factoringHard_iff_modulusFactoringHard (gen : BlumGen) :
    FactoringHard gen ↔ ModulusFactoringHard (fun n => (gen n).map BlumDesc.modulus) := by
  simp [FactoringHard, ModulusFactoringHard]

/-- Transfer `ModulusFactoringHard` on a modulus distribution to `FactoringHard` on a Blum
generator with the same modulus distribution. -/
theorem FactoringHard.of_modulusFactoringHard {modGen : ℕ → PMF ℕ} {gen : BlumGen}
    (h : ModulusFactoringHard modGen)
    (hmod : ∀ n, modGen n = (gen n).map BlumDesc.modulus) :
    FactoringHard gen :=
  (factoringHard_iff_modulusFactoringHard gen).mpr (h.congr hmod)

/-- The Rabin inversion experiment: sample `desc ← gen n` and a uniform bitstring `r` of length
`2 * N.bits.length`, set `y = (ofBits r) ^ 2 % N`, and accept when `A n (N, y)` outputs `x'` with
`x' ^ 2 % N = y`. -/
@[expose]
noncomputable def rabinInversionGame (gen : BlumGen) (A : ℕ → ℕ × ℕ → ProbComp ℕ)
    (n : ℕ) : Game := do
  let desc ← gen n
  let r ← ProbComp.eval (BitString.sampleList (2 * desc.modulus.bits.length))
  let y := rabinEval desc.modulus (ofBits r)
  let x' ← ProbComp.eval (A n (desc.modulus, y))
  return decide (x' ^ 2 % desc.modulus = y)

/-- The Rabin one-wayness assumption for `gen` ([GoldwasserBellare2008], Section 2.2.4,
Definition 2.12, p. 20; Section 2.3.4, Definition 2.36 and Theorem 2.38, pp. 29–31; Section 2.3.5,
Definition 2.45 and Theorem 2.47, pp. 32–33; originating in [Rabin1979], Section 1, Definition 1,
p. 5; Section 2, eq. (2), p. 7; Section 4, eq. (5) and Theorems 1–2, pp. 11–14): every uniform
strict PPT inverter (given `(1^n, (N, y))`) has negligible probability of outputting any modular
square root `x'` with `x' ^ 2 % N = y` (matching [GoldwasserBellare2008] Section 2.3.4's all-root
inversion of `SQUARE_n` rather than Section 2.3.5's `Q_n`-permutation restriction) on Blum moduli
drawn from an arbitrary law `gen : BlumGen`, with the preimage `x` drawn from a uniform bit string
of length `2 * N.bits.length` reduced modulo `N` rather than a uniform unit in `ℤ_N^*`. Proved
equivalent to `FactoringHard gen` (`rabinOneWay_iff_factoringHard`). -/
@[expose]
def RabinOneWay (gen : BlumGen) : Prop :=
  ∀ A : ℕ → ℕ × ℕ → ProbComp ℕ,
    IsPPTOn encModulusChallengeInput encNat
      (fun input => A input.1 input.2) →
    Negligible (fun n => Game.succProbability (rabinInversionGame gen A n))

/-- Split `N` at `g = Nat.gcd u N`, returning `(g, N / g)`. -/
@[expose]
def rabinFactorPair (u N : ℕ) : ℕ × ℕ :=
  let g := Nat.gcd u N
  (g, N / g)

/-- Explicit PPT reduction from factoring to Rabin inversion: sample `x` uniformly, check
`gcd x N`, and otherwise query the Rabin inverter `A` on `(N, x^2 mod N)` to recover
`gcd (x + x') N`. -/
@[expose] noncomputable def rabinToFactor (A : ℕ → ℕ × ℕ → ProbComp ℕ) (n N : ℕ) :
    ProbComp (ℕ × ℕ) := do
  let r ← BitString.sampleList (2 * N.bits.length)
  let x := ofBits r
  let g0 := Nat.gcd x N
  if 1 < g0 ∧ g0 < N then
    return rabinFactorPair x N
  else
    let y := rabinEval N x
    let x' ← A n (N, y)
    return rabinFactorPair (x + x') N

/-- Recombine square roots modulo Blum primes `a` and `b` via Fermat's little theorem CRT,
evaluating the modular powers via `Nat.powMod`. -/
@[expose]
def crtSqrt (y a b : ℕ) : ℕ :=
  let a' := if a = 0 then 1 else a
  let b' := if b = 0 then 1 else b
  let sp := Nat.powMod y ((a + 1) / 4) a'
  let sq := Nat.powMod y ((b + 1) / 4) b'
  let inv := Nat.powMod b (a - 2) a'
  sq + b * ((sp + a' - sq % a') * inv % a')

/-- Explicit PPT reduction from Rabin inversion to factoring: given `(n, (N, y))`, run the
factoring algorithm `F n N`; if it returns `(a, b)` with `1 < a`, `1 < b`, `a * b = N`, extract
square roots modulo `a` and `b` via `y ^ ((p + 1) / 4) % p` and combine them via Fermat's little
theorem CRT. -/
@[expose] def factorToRabin (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) (Ny : ℕ × ℕ) : ProbComp ℕ := do
  let N := Ny.1
  let y := Ny.2
  let ab ← F n N
  if 1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N then
    return crtSqrt y ab.1 ab.2
  else
    return 0

private theorem crt_combine_sq_modEq {a b y : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (ha3 : a % 4 = 3) (hb3 : b % 4 = 3) (hsq : ∃ x : ℕ, x ^ 2 ≡ y [MOD a * b]) :
    let sp := y ^ ((a + 1) / 4) % a
    let sq := y ^ ((b + 1) / 4) % b
    let inv := b ^ (a - 2) % a
    let u := (sp + a - sq % a) * inv % a
    (sq + b * u) ^ 2 ≡ y [MOD a * b] := by
  intro sp sq inv u
  rcases hsq with ⟨x, hx⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes ha hb).mpr hab)]
  have hmod_a : sq + b * u ≡ sp [MOD a] := by
    have : Fact a.Prime := ⟨ha⟩
    have hpow : (b : ZMod a) * (b : ZMod a) ^ (a - 2) = 1 := by
      rw [← pow_succ', show a - 2 + 1 = a - 1 by grind [ha.two_le], ZMod.pow_card_sub_one_eq_one
        fun h0 => hab.symm ((hb.dvd_iff_eq ha.ne_one).mp ((ZMod.natCast_eq_zero_iff b a).mp h0))]
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [u, inv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod,
      Nat.cast_sub (le_trans (Nat.mod_lt _ ha.pos).le (Nat.le_add_left a sp)),
      ZMod.natCast_self, add_zero, Nat.cast_pow]
    linear_combination ((sp : ZMod a) - (sq : ZMod a)) * hpow
  exact ⟨(hmod_a.pow 2).trans (Complexity.ModularSquareRoot.pow_add_one_div_four_sq_modEq ha ha3
      ⟨x, hx.of_dvd (dvd_mul_right a b)⟩),
    ((show sq + b * u ≡ sq [MOD b] from Nat.add_mul_mod_self_left sq b u).pow 2).trans
      (Complexity.ModularSquareRoot.pow_add_one_div_four_sq_modEq hb hb3
        ⟨x, hx.of_dvd (dvd_mul_left b a)⟩)⟩

/-- CRT square-root extraction `crtSqrt` is computable in polynomial time. -/
theorem computableInPolyTime_crtSqrt {α : Type} {enc : α ↪ List Bool}
    {y a b : α → ℕ}
    (hy : ComputableInPolyTime y enc encNat)
    (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => crtSqrt (y x) (a x) (b x)) enc encNat := by
  simp only [crtSqrt, Nat.powMod_def]
  have hpow {u e m : α → ℕ} (hu : ComputableInPolyTime u enc encNat)
      (he : ComputableInPolyTime e enc encNat) (hm : ComputableInPolyTime m enc encNat) :
      ComputableInPolyTime (fun x => u x ^ e x % (if m x = 0 then 1 else m x)) enc encNat :=
    ComputableInPolyTime.binary_powMod hu he (by realize_ppt) fun x => by split_ifs <;> omega
  have h1 := hpow (e := fun x => (a x + 1) / 4) hy (by realize_ppt) ha
  have h2 := hpow (e := fun x => (b x + 1) / 4) hy (by realize_ppt) hb
  have h3 := hpow (e := fun x => a x - 2) hb (by realize_ppt) ha
  clear hpow
  realize_ppt

private theorem computableInPolyTime_rabinFactorPair {α : Type} {enc : α ↪ List Bool}
    {u N : α → ℕ}
    (hu : ComputableInPolyTime u enc encNat)
    (hN : ComputableInPolyTime N enc encNat) :
    ComputableInPolyTime (fun x => rabinFactorPair (u x) (N x)) enc (encProd encNat encNat) := by
  realize_ppt [rabinFactorPair]

attribute [local fun_prop] computableInPolyTime_crtSqrt computableInPolyTime_rabinFactorPair

/-- `factorToRabin F` is uniform PPT whenever `F` is uniform PPT. -/
theorem isPPTOn_factorToRabin {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => F input.1 input.2)) :
    IsPPTOn encModulusChallengeInput encNat
      (fun input => factorToRabin F input.1 input.2) := by
  realize_ppt [factorToRabin, encModulusChallengeInput]

/-- `rabinToFactor A` is uniform PPT whenever `A` is uniform PPT. -/
theorem isPPTOn_rabinToFactor {A : ℕ → ℕ × ℕ → ProbComp ℕ}
    (hA : IsPPTOn encModulusChallengeInput encNat
      (fun input => A input.1 input.2)) :
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => rabinToFactor A input.1 input.2) := by
  realize_ppt [rabinToFactor, rabinEval]

/-- On a nontrivial factorization `a * b = N` of a Blum modulus, `crtSqrt` returns a square root of
every Rabin image `x ^ 2 % N`. -/
private theorem crtSqrt_sq_mod_eq {desc : BlumDesc} {a b x : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hab : a * b = desc.modulus) :
    crtSqrt (rabinEval desc.modulus x) a b ^ 2 % desc.modulus = rabinEval desc.modulus x := by
  set y := rabinEval desc.modulus x
  have hy_lt : y < desc.modulus := Nat.mod_lt _ desc.modulus_pos
  have hy_mod : x ^ 2 ≡ y [MOD a * b] := hab ▸ (Nat.mod_modEq (x ^ 2) desc.modulus).symm
  simp only [crtSqrt, show a ≠ 0 by omega, show b ≠ 0 by omega, ↓reduceIte, Nat.powMod_def]
  rcases mul_eq_mul_primes_cases desc.hp desc.hq ha hb hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [Nat.ModEq, Nat.mod_eq_of_lt hy_lt] using
      crt_combine_sq_modEq desc.hp desc.hq desc.hpq desc.hp3 desc.hq3 ⟨x, hy_mod⟩
  · simpa [Nat.ModEq, mul_comm desc.q desc.p, Nat.mod_eq_of_lt hy_lt] using
      crt_combine_sq_modEq desc.hq desc.hp desc.hpq.symm desc.hq3 desc.hp3 ⟨x, hy_mod⟩

/-- Success probability of `factoringGame gen F n` is at most that of
`rabinInversionGame gen (factorToRabin F) n`. -/
theorem succProbability_factoringGame_le (gen : BlumGen)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    Game.succProbability (factoringGame gen F n) ≤
      Game.succProbability (rabinInversionGame gen (factorToRabin F) n) := by
  simp only [factoringGame, rabinInversionGame, factorToRabin, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun desc _ =>
    (congrArg Game.succProbability (PMF.bind_const
      (ProbComp.eval (BitString.sampleList (2 * desc.modulus.bits.length))) _).symm).trans_le
      (Game.succProbability_bind_mono_on_support _ fun r _ =>
        Game.succProbability_bind_mono_on_support _ fun ab _ => ?_)
  by_cases h : 1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = desc.modulus
  · simp [Game.succProbability, h, crtSqrt_sq_mod_eq h.1 h.2.1 h.2.2]
  · simp [Game.succProbability, h]

/-- If Rabin squaring is one-way for `gen`, then factoring is hard for `gen`. -/
theorem factoringHard_of_rabinOneWay {gen : BlumGen} (h : RabinOneWay gen) :
    FactoringHard gen := fun F hF =>
  negligible_of_le (h _ (isPPTOn_factorToRabin hF)) (succProbability_factoringGame_le gen F)

private theorem tsum_uniformList_mul (L : ℕ) (g : List Bool → ℝ≥0∞) :
    (∑' r : List Bool, BitString.uniformList L r * g r) =
      (2 ^ L : ℝ≥0∞)⁻¹ * ∑ x : Fin (2 ^ L), g (List.ofFn ((BitString.equivFin L).symm x)) := by
  rw [BitString.uniformList, PMF.tsum_map_mul, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  exact congrArg _ (Fintype.sum_equiv (BitString.equivFin L) _ _ fun f => by simp)

/-- Every positive `N` satisfies `N ≤ 2 ^ (2 * N.bits.length) / N`. -/
theorem le_two_pow_two_mul_bits_length_div (N : ℕ) (hN : 0 < N) :
    N ≤ 2 ^ (2 * N.bits.length) / N := by
  have hlt : N < 2 ^ N.bits.length := Nat.size_eq_bits_len N ▸ Nat.lt_size_self N
  rw [Nat.le_div_iff_mul_le hN, two_mul, pow_add]
  exact Nat.mul_le_mul hlt.le hlt.le

/-! ### Counting Rabin preimages -/

/-- The Rabin factor pair of `u` is a nontrivial factorization of `N` exactly when `gcd u N` is a
nontrivial factor of `N`. -/
private theorem rabinFactorPair_good_iff {u N : ℕ} :
    (1 < (rabinFactorPair u N).1 ∧ 1 < (rabinFactorPair u N).2 ∧
        (rabinFactorPair u N).1 * (rabinFactorPair u N).2 = N) ↔
      1 < Nat.gcd u N ∧ Nat.gcd u N < N := by
  have hmul : Nat.gcd u N * (N / Nat.gcd u N) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right u N)
  simp only [rabinFactorPair, hmul, and_true]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by nlinarith⟩

/-- Modulo a prime, two square roots of `x' ^ 2` that agree on whether they are `≡ x'` are
congruent. -/
private theorem modEq_of_sq_modEq_of_decide_eq {p a b x' : ℕ} (hp : p.Prime)
    (ha : a ^ 2 ≡ x' ^ 2 [MOD p]) (hb : b ^ 2 ≡ x' ^ 2 [MOD p])
    (hab : a ≡ x' [MOD p] ↔ b ≡ x' [MOD p]) : a ≡ b [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, sq_eq_sq_iff_eq_or_eq_neg] at ha hb hab ⊢
  grind

/-- Numbers with congruent squares are coprime to the modulus together. -/
private theorem coprime_of_sq_modEq {N a b : ℕ} (h : a ^ 2 ≡ b ^ 2 [MOD N]) (hb : Nat.Coprime b N) :
    Nat.Coprime a N := by
  rw [← Nat.coprime_pow_left_iff two_pos] at hb ⊢
  exact h.gcd_eq.trans hb

/-- An odd prime that does not divide `x'` does not divide `u + x'` when `u ≡ x'`. -/
private theorem not_dvd_add_of_modEq {p u x' : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpx : ¬ p ∣ x')
    (hu : u ≡ x' [MOD p]) : ¬ p ∣ u + x' := fun h =>
  ((Nat.Prime.dvd_mul hp).mp
    (by simpa [two_mul] using ((hu.add_right x').dvd_iff dvd_rfl).mp h)).elim
    (fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)) hpx

/-- A residue modulo `p * q` that is `≡ x'` modulo `p` and `≡ -x'` modulo `q`. -/
private theorem exists_crt_root {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (x' : ℕ) :
    ∃ r < p * q, r ≡ x' [MOD p] ∧ q ∣ r + x' := by
  let c := Nat.chineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) x' ((q - 1) * x')
  refine ⟨c, Nat.chineseRemainder_lt_mul _ _ _ hp.ne_zero hq.ne_zero, c.property.1,
    Nat.modEq_zero_iff_dvd.mp ((c.property.2.add_right x').trans ?_)⟩
  rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left x' hq.pos)]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q x')

/-- Each residue class modulo `N` contains at least `2 ^ L / N` numbers below `2 ^ L`. -/
theorem le_card_residueClass {N L r : ℕ} (hr : r < N) :
    2 ^ L / N ≤ (Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % N = r)).card := by
  simpa using Finset.card_le_card_of_injOn (s := Finset.univ)
    (t := Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % N = r))
    (fun m : Fin (2 ^ L / N) => ⟨m.val * N + r, by
      nlinarith [Nat.mul_le_mul_right N m.isLt, Nat.div_mul_le_self (2 ^ L) N]⟩)
    (fun m _ => by simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr])
    (fun _ _ _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega)
      (Nat.add_right_cancel (congrArg Fin.val h))))

/-- At most `4 * (2 ^ L / (p * q) + 1)` numbers below `2 ^ L` square to `x' ^ 2` modulo
`p * q`: such an `x` is determined by its quotient by `p * q` and by whether it is `≡ x'`
modulo `p` and modulo `q`. -/
private theorem card_sq_modEq_le {p q L x' : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (Finset.univ.filter (fun x : Fin (2 ^ L) => x.val ^ 2 ≡ x' ^ 2 [MOD p * q])).card ≤
      4 * (2 ^ L / (p * q) + 1) := by
  simpa [Fintype.card_prod] using Finset.card_le_card_of_injOn
    (fun x : Fin (2 ^ L) => ((decide (x.val ≡ x' [MOD p]), decide (x.val ≡ x' [MOD q])),
      (⟨x.val / (p * q), Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le)⟩ :
        Fin (2 ^ L / (p * q) + 1))))
    (fun _ _ => Finset.mem_univ _) fun x₁ hx₁ x₂ hx₂ heq => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx₁ hx₂
      simp only [Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at heq
      obtain ⟨⟨hbp, hbq⟩, hdiv⟩ := heq
      have hmod : x₁.val % (p * q) = x₂.val % (p * q) :=
        (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hpq)).mp
          ⟨modEq_of_sq_modEq_of_decide_eq hp (hx₁.of_dvd (dvd_mul_right p q))
            (hx₂.of_dvd (dvd_mul_right p q)) hbp,
           modEq_of_sq_modEq_of_decide_eq hq (hx₁.of_dvd (dvd_mul_left q p))
            (hx₂.of_dvd (dvd_mul_left q p)) hbq⟩
      exact Fin.ext (by grind [Nat.div_add_mod x₁.val (p * q), Nat.div_add_mod x₂.val (p * q)])

/-- Every number below `2 ^ L` in a CRT mixed-sign class (`≡ x'` modulo `a` and `≡ -x'` modulo `b`)
is a coprime square root of `x' ^ 2` modulo `N = a * b` that splits `N` via `gcd (x + x') N`. -/
private theorem residueClass_subset_rabin_split {a b N L x' r : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (ha2 : a ≠ 2) (hax : ¬ a ∣ x')
    (hx' : Nat.Coprime x' N) (habN : a * b = N) (hra : r ≡ x' [MOD a]) (hrb : b ∣ r + x') :
    Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % N = r) ⊆
      ((Finset.univ.filter (fun x : Fin (2 ^ L) => Nat.gcd x.val N = 1)).filter
        (fun x => x' ^ 2 % N = x.val ^ 2 % N)).filter
          (fun x => 1 < Nat.gcd (x.val + x') N ∧ Nat.gcd (x.val + x') N < N) := by
  subst habN
  intro x hx
  have hxr : x.val ≡ r [MOD a * b] :=
    ((Finset.mem_filter.mp hx).2 ▸ Nat.mod_modEq x.val (a * b)).symm
  have hxa : x.val ≡ x' [MOD a] := (hxr.of_dvd (dvd_mul_right a b)).trans hra
  have hxb : b ∣ x.val + x' :=
    (((hxr.of_dvd (dvd_mul_left b a)).add_right x').dvd_iff dvd_rfl).mpr hrb
  have hsq : x.val ^ 2 ≡ x' ^ 2 [MOD a * b] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes ha hb).mpr hab)).mp
      ⟨hxa.pow 2, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, eq_neg_of_add_eq_zero_left
      (by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hxb :
        (x.val : ZMod b) + x' = 0), neg_sq]
  simpa using ⟨⟨coprime_of_sq_modEq hsq hx', hsq.symm⟩,
    hb.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos ha.pos hb.pos))
      (Nat.dvd_gcd hxb (dvd_mul_left b a))),
    lt_of_le_of_ne (Nat.le_of_dvd (Nat.mul_pos ha.pos hb.pos) (Nat.gcd_dvd_right _ _)) fun h =>
      not_dvd_add_of_modEq ha ha2 hax hxa ((dvd_mul_right a b).trans (h ▸ Nat.gcd_dvd_left _ _))⟩

/-- At most `2 ^ L / N + 1` numbers below `2 ^ L` lie in a given residue class modulo `N`. -/
private theorem card_residueClass_le {N L r : ℕ} :
    (Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % N = r)).card ≤ 2 ^ L / N + 1 := by
  simpa using Finset.card_le_card_of_injOn
    (fun x : Fin (2 ^ L) => (⟨x.val / N, Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le)⟩ :
      Fin (2 ^ L / N + 1))) (fun _ _ => Finset.mem_univ _) fun x₁ hx₁ x₂ hx₂ heq => by
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx₁ hx₂
    exact Fin.ext (by grind [Nat.div_add_mod x₁.val N, Nat.div_add_mod x₂.val N])

/-- For distinct primes `p, q` and `k = 2 ^ L / (p * q) ≥ 1`, at most twice as many numbers below
`2 ^ L` share a factor with `p * q` as have a nontrivial gcd with it: the multiples of `p * q`
number at most `k + 1`, while the classes of `p` and `q` modulo `p * q` contribute at least `2 * k`
numbers with nontrivial gcd. -/
private theorem card_not_coprime_le {p q L : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hk : 1 ≤ 2 ^ L / (p * q)) :
    (Finset.univ.filter (fun x : Fin (2 ^ L) => ¬Nat.gcd x.val (p * q) = 1)).card ≤
      2 * (Finset.univ.filter (fun x : Fin (2 ^ L) =>
        1 < Nat.gcd x.val (p * q) ∧ Nat.gcd x.val (p * q) < p * q)).card := by
  set N := p * q
  set nt := Finset.univ.filter (fun x : Fin (2 ^ L) => 1 < Nat.gcd x.val N ∧ Nat.gcd x.val N < N)
  have hN : 0 < N := Nat.mul_pos hp.pos hq.pos
  have hsplit : Finset.univ.filter (fun x : Fin (2 ^ L) => ¬Nat.gcd x.val N = 1) ⊆
      Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % N = 0) ∪ nt := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, nt] at hx ⊢
    rcases (Nat.le_of_dvd hN (Nat.gcd_dvd_right x.val N)).lt_or_eq with h2 | h2
    · exact Or.inr ⟨by grind [Nat.gcd_pos_of_pos_right x.val hN], h2⟩
    · exact Or.inl (Nat.mod_eq_zero_of_dvd (h2 ▸ Nat.gcd_dvd_left x.val N))
  have hclass (d : ℕ) (hd1 : 1 < d) (hdN : d < N) (hd : d ∣ N) :
      Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % N = d) ⊆ nt := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, nt] at hx ⊢
    rw [Nat.gcd_comm, Nat.gcd_rec, hx, Nat.gcd_comm, Nat.gcd_eq_right hd]
    exact ⟨hd1, hdN⟩
  have hpN : p < N := lt_mul_of_one_lt_right hp.pos hq.one_lt
  have hqN : q < N := lt_mul_of_one_lt_left hq.pos hp.one_lt
  have hdisj : Disjoint (Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % N = p))
      (Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % N = q)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => hpq (h1.symm.trans h2)
  finset_card [hclass p hp.one_lt hpN (dvd_mul_right p q),
    hclass q hq.one_lt hqN (dvd_mul_left q p), le_card_residueClass (L := L) hpN,
    le_card_residueClass (L := L) hqN, card_residueClass_le (N := N) (L := L) (r := 0)]

/-- For distinct odd primes `p, q` with `2 ≤ 2 ^ L / (p * q)` and any `x'`, at least a third of
the units `x < 2 ^ L` with `x ^ 2 ≡ x' ^ 2 [MOD p * q]` split `p * q` through
`gcd (x + x') (p * q)`. There are at most `4 * (k + 1)` such units for `k = 2 ^ L / (p * q)`,
and the two mixed classes, `≡ x'` modulo one prime and `≡ -x'` modulo the other, contribute at
least `2 * k` splitting ones. -/
private theorem rabin_fiber_card_le {p q L x' : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hk : 2 ≤ 2 ^ L / (p * q)) :
    ((Finset.univ.filter (fun x : Fin (2 ^ L) => Nat.gcd x.val (p * q) = 1)).filter
        (fun x => x' ^ 2 % (p * q) = x.val ^ 2 % (p * q))).card ≤
      3 * (((Finset.univ.filter (fun x : Fin (2 ^ L) => Nat.gcd x.val (p * q) = 1)).filter
        (fun x => x' ^ 2 % (p * q) = x.val ^ 2 % (p * q))).filter
          (fun x => 1 < Nat.gcd (x.val + x') (p * q) ∧
              Nat.gcd (x.val + x') (p * q) < p * q)).card := by
  set N := p * q
  set S := (Finset.univ.filter (fun x : Fin (2 ^ L) => Nat.gcd x.val N = 1)).filter
    (fun x => x' ^ 2 % N = x.val ^ 2 % N)
  rcases S.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · simp [hempty]
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
  have hx' : Nat.Coprime x' N := coprime_of_sq_modEq hx₀.2 hx₀.1
  have hpx : ¬p ∣ x' := hp.coprime_iff_not_dvd.mp (hx'.symm.coprime_dvd_left (dvd_mul_right p q))
  have hqx : ¬q ∣ x' := hq.coprime_iff_not_dvd.mp (hx'.symm.coprime_dvd_left (dvd_mul_left q p))
  have hupper : S.card ≤ 4 * (2 ^ L / N + 1) :=
    (Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hx).2.symm⟩).trans (card_sq_modEq_le (x' := x') hp hq hpq)
  obtain ⟨r₁, hr₁N, hr₁p, hr₁q⟩ := exists_crt_root hp hq hpq x'
  obtain ⟨r₂, hr₂N, hr₂q, hr₂p⟩ := exists_crt_root hq hp hpq.symm x'
  have hdisj : Disjoint (Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % N = r₁))
      (Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % N = r₂)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      not_dvd_add_of_modEq hp hp2 hpx hr₁p (h1.symm.trans h2 ▸ hr₂p)
  finset_card [residueClass_subset_rabin_split hp hq hpq hp2 hpx hx' rfl hr₁p hr₁q,
    residueClass_subset_rabin_split hq hp hpq.symm hq2 hqx hx' (mul_comm q p) hr₂q hr₂p,
    le_card_residueClass (N := N) (L := L) hr₁N,
    le_card_residueClass (N := N) (L := L) (mul_comm q p ▸ hr₂N)]

/-- The counting core of the Rabin-to-factoring reduction, for an arbitrary inverter
distribution `P`: summed over the `2 ^ L` draws `x`, the probability that `P` inverts
`x ^ 2 % N` is at most three times the probability that the reduction splits `N`, either through
`gcd x N` directly or through `gcd (x + x') N` for the inverter's answer `x'`. -/
private theorem sum_rabin_success_le {p q L : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hk : 2 ≤ 2 ^ L / (p * q)) (P : ℕ → PMF ℕ) :
    ∑ x : Fin (2 ^ L), ∑' x', P (rabinEval (p * q) x.val) x' *
        (if x' ^ 2 % (p * q) = rabinEval (p * q) x.val then 1 else 0) ≤
      3 * ∑ x : Fin (2 ^ L),
        if 1 < Nat.gcd x.val (p * q) ∧ Nat.gcd x.val (p * q) < p * q then 1
        else ∑' x', P (rabinEval (p * q) x.val) x' *
          (if 1 < Nat.gcd (x.val + x') (p * q) ∧ Nat.gcd (x.val + x') (p * q) < p * q then 1
           else 0) := by
  set N := p * q
  set U := Finset.univ.filter (fun x : Fin (2 ^ L) => Nat.gcd x.val N = 1)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin (2 ^ L) => Nat.gcd x.val N = 1),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (2 ^ L) => Nat.gcd x.val N = 1),
    mul_add]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_ite_of_false fun x hx => by grind,
      ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x' => ?_
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    set S := U.filter (fun x => x' ^ 2 % N = rabinEval N x.val)
    set T := S.filter (fun x => 1 < Nat.gcd (x.val + x') N ∧ Nat.gcd (x.val + x') N < N)
    have hP {x : Fin (2 ^ L)} (hx : x ∈ S) : P (rabinEval N x.val) x' = P (x' ^ 2 % N) x' :=
      congrArg (fun k => P k x') (Finset.mem_filter.mp hx).2.symm
    rw [Finset.sum_congr rfl fun _ hx => hP hx, Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (show (S.card : ℝ≥0∞) ≤ 3 * T.card by
      exact_mod_cast rabin_fiber_card_le hp hq hpq hp2 hq2 hk) zero_le).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_congr rfl fun _ hx => hP (Finset.mem_filter.mp hx).1]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset fun x hx => by grind) zero_le
  · calc _ ≤ ((Finset.univ.filter (fun x : Fin (2 ^ L) => ¬Nat.gcd x.val N = 1)).card : ℝ≥0∞) := by
          rw [← nsmul_one, ← Finset.sum_const]
          exact Finset.sum_le_sum fun x _ => (tsum_le_tsum fun x' =>
            mul_le_of_le_one_right zero_le (by split_ifs <;> simp)).trans_eq (PMF.tsum_coe _)
      _ ≤ 3 * (Finset.univ.filter (fun x : Fin (2 ^ L) =>
            1 < Nat.gcd x.val N ∧ Nat.gcd x.val N < N)).card := by
          exact_mod_cast (card_not_coprime_le hp hq hpq (by grind)).trans
            (Nat.mul_le_mul_right _ (by omega))
      _ ≤ _ := by
          rw [← nsmul_one, ← Finset.sum_const]
          exact mul_le_mul_of_nonneg_left ((Finset.sum_congr rfl fun x hx =>
            (ite_eq_left (Finset.mem_filter.mp hx).2).symm).trans_le
              (Finset.sum_le_sum_of_subset fun x hx => by grind)) zero_le

/-- Success probability of `rabinInversionGame gen A n` is at most `3` times that of
`factoringGame gen (rabinToFactor A) n`. -/
theorem succProbability_rabinInversionGame_le (gen : BlumGen)
    (A : ℕ → ℕ × ℕ → ProbComp ℕ) (n : ℕ) :
    Game.succProbability (rabinInversionGame gen A n) ≤
      3 * Game.succProbability (factoringGame gen (rabinToFactor A) n) := by
  suffices rabinInversionGame gen A n true ≤ 3 * factoringGame gen (rabinToFactor A) n true by
    ennreal_to_nnreal [Game.succProbability] using this
  simp only [rabinInversionGame, factoringGame, Bind.bind, Pure.pure, PMF.bind_apply,
    PMF.pure_apply, BitString.eval_sampleList, eq_comm (a := true), decide_eq_true_eq]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun desc => ?_
  rw [mul_left_comm]
  gcongr
  simp only [rabinToFactor, ProbComp.eval_bind, BitString.eval_sampleList, PMF.tsum_bind_mul,
    tsum_uniformList_mul, ofBits_ofFn, Equiv.apply_symm_apply]
  rw [mul_left_comm]
  gcongr
  refine (sum_rabin_success_le desc.hp desc.hq desc.hpq (by grind [desc.three_le_p])
    (by grind [desc.three_le_q])
    (le_trans (by grind [desc.twentyOne_le_modulus])
      (le_two_pow_two_mul_bits_length_div desc.modulus desc.modulus_pos))
    fun y => ProbComp.eval (A n (desc.modulus, y))).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · simp only [ProbComp.eval_pure, PMF.tsum_pure_mul, rabinFactorPair_good_iff, h, and_self,
      ↓reduceIte]
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.tsum_bind_mul, PMF.tsum_pure_mul,
      rabinFactorPair_good_iff]

/-- If factoring is hard for `gen`, then Rabin squaring is one-way for `gen`. -/
theorem rabinOneWay_of_factoringHard {gen : BlumGen} (h : FactoringHard gen) :
    RabinOneWay gen := fun A hA =>
  negligible_of_le ((h _ (isPPTOn_rabinToFactor hA)).const_mul 3)
    (succProbability_rabinInversionGame_le gen A)

/-- Equivalence of Rabin one-wayness and integer factoring hardness for Blum modulus generators. -/
theorem rabinOneWay_iff_factoringHard (gen : BlumGen) :
    RabinOneWay gen ↔ FactoringHard gen :=
  ⟨factoringHard_of_rabinOneWay, rabinOneWay_of_factoringHard⟩

/-- **Quadratic residuosity hardness implies `FactoringHard`** for any Blum modulus generator `gen`
whose modulus distribution matches `setup`. -/
theorem QuadraticResiduosityHard.factoringHard {setup : ℕ → PMF ModulusDesc} {gen : BlumGen}
    (h : QuadraticResiduosityHard setup)
    (hmod : ∀ n, (setup n).map ModulusDesc.modulus = (gen n).map BlumDesc.modulus) :
    FactoringHard gen :=
  FactoringHard.of_modulusFactoringHard h.modulusFactoringHard hmod

end Cslib.Crypto
