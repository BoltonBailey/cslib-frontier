/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
import CslibFrontier.Crypto.Computational.OneWayToPRF
import CslibFrontier.Crypto.Computational.PRGToOneWay
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Probabilistic Programs and Cryptography" =>
%%%
tag := "cryptography"
%%%

Cryptographic theorems in `cslib-frontier` connect three layers without shortcuts: programs written
in `do`-notation over fair coin tosses, exact probability distributions via `PMF`, and uniform
strict polynomial-time Turing-machine certificates. Every reduction is an explicit program whose
efficiency follows from the adversary's certificate, so a hardness assumption can be applied only
to reductions that genuinely run in polynomial time.

```
import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
import CslibFrontier.Crypto.Computational.OneWayToPRF
import CslibFrontier.Crypto.Computational.PRGToOneWay
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal
```

```lean -show
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal
```

# The `ProbComp` Monad and Semantic Laws
%%%
tag := "probcomp-monad"
%%%

A randomized computation of type {name}`ProbComp` `α` is a finite program tree built from `pure`,
monadic bind (`do`-notation) and fair coin flips ({name}`ProbComp.uniform` `Bool`, generalized to
bit vectors and lists such as {name}`BitString.sampleList`). Keeping program syntax distinct from
measures lets the same program have both a probability law and a machine running time.

{name}`ProbComp.eval` interprets any `ProbComp α` as a discrete probability mass function `PMF α`.
For example, tossing a fair coin and XORing it with any fixed secret bit `m` gives the exact
uniform distribution on `Bool`—the one-bit one-time pad:

```lean
/-- Encrypt a single bit by XORing with a freshly sampled fair coin. -/
noncomputable def oneBitPad (m : Bool) : ProbComp Bool := do
  let key ← ProbComp.uniform Bool
  return xor key m

/-- Regardless of `m`, the ciphertext bit has probability `1/2` of being `c`. -/
theorem eval_oneBitPad_eq (m : Bool) :
    ProbComp.eval (oneBitPad m) = PMF.uniformOfFintype Bool := by
  -- Compare probability masses pointwise at each output bit `c : Bool`.
  ext c
  unfold oneBitPad
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply,
    Fintype.card_bool, tsum_fintype]
  -- Check all four `(m, c)` cases on the two-term sum over `key : Bool`.
  cases m <;> cases c <;> simp
```

Therefore `oneBitPad false` and `oneBitPad true` denote the *exact same* `PMF Bool`, so no
adversary—even a computationally unbounded one—gains any advantage between them.

# Strict Polynomial Time and the `ppt` Tactic
%%%
tag := "ppt-tactic"
%%%

{name}`IsPPTOn` `encIn encOut prog` states that a single probabilistic multi-tape Turing machine
realizes `prog`, reading `encIn x`, tossing independent fair coins and outputting a sample from
`ProbComp.eval (prog x)` encoded under `encOut`, within a strict polynomial time bound in
`(encIn x).length` across all coin sequences.

For cryptographic algorithms and adversaries indexed by a security parameter `n : ℕ`,
{name}`IsPPT` `encOut A` specializes `IsPPTOn` to input `(n, word)` with `n` encoded in unary
({name}`encUnary`) and `word` as raw bits ({name}`encBits`), so the machine's budget is polynomial
in `n + word.length`.

The `ppt` tactic discharges {name}`IsPPTOn` and {name}`IsPPT` goals automatically by stepping
through `do`-binds, pairing coin-sampling rules with `polytime` on deterministic expressions, and
composing local subroutine certificates:

```lean
example : IsPPTOn encBits encBits (fun word => do
    let coin ← ProbComp.uniform Bool
    return if coin then word.reverse else word) := by
  ppt

/-- A reduction calling an opaque PPT adversary and checking its output. -/
example (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits)
    (adversary : Inverter) (hA : IsPPT encBits adversary) :
    IsPPT encBool (fun n y => do
      let x ← adversary n y
      return f x == y) := by
  ppt
```

# Negligible Functions and Security Games
%%%
tag := "negligible-and-games"
%%%

A nonnegative error function `ε : ℕ → ℝ≥0` is {name}`Negligible` when it vanishes faster than
every inverse polynomial `1 / n ^ c` as `n → ∞`. Negligible functions contain every geometric decay
`r ^ n` with `r < 1` ({name}`negligible_geometric`), are closed under addition and polynomial
scaling, and dominate smaller functions ({name}`negligible_of_le`). The `negligible` tactic closes
routine combinations from local `Negligible` hypotheses and exponential tails:

```lean
example {ε₁ ε₂ : ℕ → ℝ≥0} (h₁ : Negligible ε₁) (h₂ : Negligible ε₂) :
    Negligible (fun n => ε₁ n + 2 * ε₂ n + (1 / 2 : ℝ≥0) ^ n) := by
  negligible
```

A {name}`Game` is a Boolean outcome law `PMF Bool`. Its winning probability is
{name}`Game.succProbability` `g = (g true).toNNReal`, and the distinguishing advantage between two
worlds `g₀` and `g₁` is {name}`Game.advantage` `g₀ g₁ = nndist (succProbability g₀) (succProbability g₁)`—nonnegative by construction, symmetric ({name}`Game.advantage_comm`), and obeying the
triangle inequality ({name}`Game.advantage_triangle`) for game-hopping hybrid arguments.

{name}`Game.Indistinguishable` `real ideal Admissible` asserts that every adversary in `Admissible`
achieves {name}`Negligible` advantage between `real A n` and `ideal A n`. Both search and decision
notions are instances of this single predicate:

* {name}`ComputationallyIndistinguishable` `X Y` compares giving a sample from `X n` versus `Y n`
  to any uniform strict-PPT {name}`Distinguisher` (`IsPPT encBool`).
* {name}`OneWay` `f` pairs `ComputableInPolyTime f encBits encBits` with indistinguishability of
  {name}`inversionGame` `f A n` from `PMF.pure false` against every `IsPPT encBits`
  {name}`Inverter` ({name}`OneWay.inversion_negligible`).
* {name}`PseudorandomGenerator` `G ℓ` states that `G` is polynomial-time, stretches every `n`-bit
  seed to `ℓ n > n` bits, and generates an ensemble indistinguishable from uniform `ℓ n`-bit words
  ({name}`PseudorandomGenerator.indistinguishable`).

# Walkthrough: A Length-Doubling PRG Is One-Way
%%%
tag := "prg-to-owf-walkthrough"
%%%

Every security reduction follows four steps: write the reduction as an explicit program, certify
its efficiency with `ppt`, relate the adversary's winning probability to the reduction's advantage
plus an information-theoretic error, and conclude with negligibility. Here is the complete pattern
for proving that a pseudorandom generator `G` with `2 * n ≤ ℓ n` is one-way
({name}`PseudorandomGenerator.oneWay`), following `CslibFrontier.Crypto.Computational.PRGToOneWay`.

## Steps 1 & 2: The Reduction and Its PPT Witness
%%%
tag := "prg-owf-reduction"
%%%

Given a candidate inverter `A : Inverter`, build a PRG distinguisher {name}`PRGToOneWay.test` `G A`:
on security parameter `n` and challenge string `y`, run `A n y` to get a candidate preimage `x`,
and output `true` precisely when `G x == y`. Because `G` is polynomial-time and `A` satisfies
`IsPPT encBits`, `ppt` certifies the distinguisher immediately:

```lean
example (G : List Bool → List Bool) (A : Inverter) :
    PRGToOneWay.test G A = fun n y => do
      let x ← A n y
      return G x == y :=
  rfl

example {G : List Bool → List Bool} {A : Inverter}
    (hG : ComputableInPolyTime G encBits encBits)
    (hA : IsPPT encBits A) :
    IsPPT encBool (PRGToOneWay.test G A) := by
  unfold PRGToOneWay.test
  ppt
```

## Steps 3 & 4: Advantage Bound and Asymptotic Conclusion
%%%
tag := "prg-owf-conclusion"
%%%

Examine the two PRG worlds for `D = PRGToOneWay.test G A`:

1. *Real world* (`y = G s` for uniform `n`-bit `s`): `D` accepts iff `G (A n (G s)) = G s`, which
   is definitionally {name}`inversionGame` `G A n` ({name}`PRGToOneWay.inversionGame_eq_prgRealGame`).
2. *Ideal world* (`y` uniform of length `ℓ n`): `D` can output `true` only when `y` actually lies
   in the image of `G`. Suppose every possible preimage of an `ℓ n`-bit word lives in a finite set
   `P n` of size at most `ε n * 2 ^ ℓ n` (when `2 * n ≤ ℓ n`, every such seed has length at most
   `ℓ n - n`, giving fraction `2 / 2 ^ n`). Then at most `#(P n)` of the `2 ^ ℓ n` uniform strings
   have _any_ preimage, so `D` accepts in the ideal world with probability at most `ε n`
   ({name}`PRGToOneWay.succProbability_uniformList_test_le`).

Now follow the asymptotic proof goal step by step:

```lean
example {G : List Bool → List Bool} {ℓ : ℕ → ℕ}
    (hG : PseudorandomGenerator G ℓ) {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (P : ℕ → Finset (List Bool))
    (hP : ∀ n (x : List Bool), ℓ x.length = ℓ n → x ∈ P n)
    (hcard : ∀ n, ((P n).card : ℝ≥0) ≤ ε n * 2 ^ ℓ n) :
    OneWay G := by
  -- Reduce `OneWay G` to negligible inversion success for any PPT inverter `A`.
  refine OneWay.of_inversion_negligible hG.polyTime fun A hA => ?_
  -- Apply PRG security to the explicit reduction `test G A` via its PPT proof.
  have hAdv : Negligible (fun n => Game.advantage
      (distinguishingGame (generatorEnsemble G n) (PRGToOneWay.test G A n))
      (distinguishingGame (BitString.uniformList (ℓ n))
        (PRGToOneWay.test G A n))) :=
    hG.indistinguishable (PRGToOneWay.test G A)
      (PRGToOneWay.isPPT_test hG.polyTime hA)
  -- Bound inversion at each `n` by PRG advantage plus ideal-world `ε n`.
  refine negligible_of_le (hAdv.add_fun hε) fun n => ?_
  -- Rewrite the inversion game as the real PRG experiment.
  rw [PRGToOneWay.inversionGame_eq_prgRealGame, eval_prgRealGame]
  -- By `p_real ≤ nndist p_real p_ideal + p_ideal`, leave only `p_ideal ≤ ε n`.
  exact ((NNReal.le_add_nndist _ _).trans_eq (add_comm _ _)).trans <| by
    gcongr
    exact PRGToOneWay.succProbability_uniformList_test_le
      hG.length_eq A n (P n) (hP n) (ε n) (hcard n)
```

Notice what the statement assumes: _only_ `PseudorandomGenerator G ℓ` and the counting bound—nothing
about the constructed reduction `PRGToOneWay.test G A`. Instantiating `P n` with words of length at
most `ℓ n - n` gives {name}`PseudorandomGenerator.oneWay` when `2 * n ≤ ℓ n`, and composing with
truncation, stretch amplification, the Håstad–Impagliazzo–Levin–Luby / Holenstein OWF-to-PRG
theorem and the Goldreich–Goldwasser–Micali tree completes the uniform symmetric-key foundation:

```lean
example : (∃ f : List Bool → List Bool, OneWay f) ↔
    ∃ (G : List Bool → List Bool) (ℓ : ℕ → ℕ), PseudorandomGenerator G ℓ :=
  exists_oneWay_iff_exists_pseudorandomGenerator

example {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ F : List Bool → List Bool → List Bool, PseudorandomFunction F :=
  hf.exists_pseudorandomFunction
```

From a {name}`PseudorandomFunction`, the library builds CPA-secure symmetric encryption
({name}`PseudorandomFunction.indcpa_prfCipher`) and IND-CCA authenticated encryption via
Encrypt-then-MAC ({name}`PseudorandomFunction.indcca_prfEncryptThenMAC`).

# Public-Key Reductions and the Assumptions Inventory
%%%
tag := "public-key-and-assumptions"
%%%

Public-key theorems obey the same discipline across multi-hop game proofs. In Hashed ElGamal key
encapsulation ({name}`PrimeOrderGroupFamily.DDH.kemINDCPA_hashedElGamalEncapsProb`, hashing the
Diffie–Hellman element alone over a deterministic group schedule `d : ℕ → F.Desc`, as in Boneh and
Shoup's Remark 11.1 and Theorem 11.5), the proof hops from the real KEM game to the real Decisional
Diffie–Hellman game, across DDH to a random group triple, across key-derivation security
({name}`PrimeOrderGroupFamily.SecureKDF`) to a uniform session key, and back to the ideal KEM
game—carrying the explicit `4 / 2 ^ n` statistical tail of bounded-trial exponent rejection
sampling:

```lean
example {F : PrimeOrderGroupFamily} {keyLen : ℕ → ℕ}
    {H : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hKDF : F.SecureKDF (fun n => PMF.pure (d n)) H keyLen)
    (hH : ComputableInPolyTime H (encPair F.encDesc encBits) encBits) :
    Encryption.KEMINDCPA keyLen (F.elGamalKeyGenProb d)
      (F.hashedElGamalEncapsProb H d) := by
  intro distinguisher hD
  have _ := hDDH _
    (F.isPPT_kdfToDDHDistinguisher hH (F.isPPT_kemToKDFDistinguisher hD))
  have _ := hKDF _ (F.isPPT_kemToKDFDistinguisher hD)
  negligible using
    F.advantage_kemGame_hashedElGamalEncapsProb_le keyLen H d distinguisher
```

Composing that KEM with any uniform one-time semantically secure symmetric cipher yields IND-CPA
hybrid public-key encryption ({name}`PrimeOrderGroupFamily.DDH.wordINDCPA_hybrid_hashedElGamal`).

Because a security theorem is only as meaningful as the hardness hypotheses it rests on, every
named cryptographic assumption in the library—such as {name}`OneWay`,
{name}`PrimeOrderGroupFamily.DDH`, Decision LWE, and quadratic residuosity—is registered in the
[hardness assumptions inventory][assumptions] and checked in CI. Each entry records whether the
assumption is *standard* (matched to a cited textbook or paper definition, with every model
deviation such as uniform vs. non-uniform adversaries stated explicitly), *novel*, or generic
*vocabulary* (like {name}`ComputationallyIndistinguishable`). A headline security theorem never
takes an unproved premise about its own reduction, simulator or extractor, and never hides an
idealized sampler inside a standard name.

[assumptions]: https://github.com/cslib-community/cslib-frontier/blob/main/manual/programs-crypto-and-probability/assumptions.md
