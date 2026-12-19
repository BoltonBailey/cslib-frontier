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
import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Game.Hop
import CslibFrontier.Crypto.Primitives.ByteString
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Notation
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
import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Game.Hop
import CslibFrontier.Crypto.Primitives.ByteString
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Notation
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
worlds `g₀` and `g₁` is {name}`Game.advantage` `g₀ g₁ = nnDist (succProbability g₀) (succProbability g₁)`—nonnegative by construction, symmetric ({name}`Game.advantage_comm`), and obeying the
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
  -- By `p_real ≤ nnDist p_real p_ideal + p_ideal`, leave only `p_ideal ≤ ε n`.
  exact ((NNReal.le_add_nnDist _ _).trans_eq (add_comm _ _)).trans <| by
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
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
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

# An End-to-End Cryptographer's Playbook
%%%
tag := "cryptographers-playbook"
%%%

When formalizing a new cryptographic construction in `cslib-frontier`, keep four linked pillars
attached to the *same* scheme definitions so that byte-level specs, test vectors, security proofs,
experiment regression checks, and Turing-machine complexity certificates can never drift apart:

1. *Byte-level executable spec + `decide` test vectors* built on the library's byte boundary and
   referencing the exact shared wire operation.
2. *Canonical security game and game-hop reduction* using {name}`Game.advantage` (in `ℝ≥0`) and
   `Pr[e]` / `≈[ε]` (in `ℝ`, from `CslibFrontier.Languages.Probabilistic.Notation` and
   `CslibFrontier.Crypto.Game.Hop`).
3. *Checked negative regression check* achieving `Game.advantage ... = 1` on a broken variant inside
   the exact same raw game, confirming that the experiment genuinely separates its two branches.
4. *Uniform strict-PPT lowering* via `ppt` for the scheme, reduction, and test, closing the
   asymptotic {name}`Negligible` theorem.

The self-contained template below walks through all four pillars on one unified example
(`Playbook`): a PRG-backed XOR stream cipher with a byte-level wrapper on the exact-length byte
boundary in Pillar 1 and a bit-level security proof in Pillars 2 and 4. Be explicit about the exact
security model before adapting this template: `lrGame` formalizes *one-time, single-challenge
left-or-right indistinguishability*—at security parameter `n`, it samples one fresh `n`-bit seed,
encrypts one of two deterministic polynomial-time message families `m₀, m₁ : ℕ → List Bool` of bit
length `ℓ n` (not required to be byte-aligned), and gives that single ciphertext to a uniform
strict-PPT distinguishing test (`IsPPT encBool`). For adaptive or multi-message security (such as
IND-CPA with an encryption oracle), replace `lrGame` with an oracle-backed experiment like
{name}`PseudorandomFunction.indcpa_prfCipher`. Once that model matches your target notion, copy this
skeleton and replace `xorPad`, `streamEnc`, and `lrGame` with your own primitive and experiment.

## Pillar 1: Byte-Level Executable Spec and Checked Test Vector
%%%
tag := "playbook-spec-vectors"
%%%

Use {name}`Byte` (`Fin (2 ^ 8)`), {name}`bytesToBitsBE`, and {name}`bitsToFixedBytesBE` (which
reads big-endian 8-bit chunks via {name}`byteOfBitsBE` and satisfies the exact-length round trip
{name}`bytesToBitsBE_bitsToFixedBytesBE`) from `CslibFrontier.Crypto.Primitives.ByteString` to
bridge human-readable byte strings and raw bit words without reimplementing byte codecs. Build the
byte-level entry point `encryptBytes` directly on top of the wire operation `xorPad` and enforce
equal pad and message lengths explicitly (returning `none` on mismatched lengths instead of letting
`List.zipWith` silently truncate to the shorter input). Prove bit-level agreement with `xorPad` via
{name}`bytesToBitsBE_bitsToFixedBytesBE`, and check a concrete 3-byte hex test vector, its
round-trip inverse, and a mismatched-length boundary case directly on `encryptBytes` with
`decide`—never re-implementing the cipher inside the test:

```lean
namespace Playbook

/-- Wire-level XOR pad shared by encryption, decryption, and reductions.
Callers supply equal-length bit lists (`List.zipWith` truncates otherwise). -/
def xorPad (pad msg : List Bool) : List Bool := List.zipWith xor pad msg

/-- Byte-level XOR cipher built on `xorPad` and `bitsToFixedBytesBE`,
returning `none` when `pad` and `msg` have different byte lengths. -/
def encryptBytes (pad msg : List Byte) : Option (List Byte) :=
  if pad.length = msg.length then
    some (bitsToFixedBytesBE msg.length
      (xorPad (bytesToBitsBE pad) (bytesToBitsBE msg))).toList
  else
    none

/-- On equal-length byte inputs, `encryptBytes` agrees bit-for-bit with
`xorPad`. -/
theorem bytesToBitsBE_encryptBytes {pad msg out : List Byte}
    (h : encryptBytes pad msg = some out) :
    bytesToBitsBE out = xorPad (bytesToBitsBE pad) (bytesToBitsBE msg) := by
  by_cases hlen : pad.length = msg.length
  · simp only [encryptBytes, hlen, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact bytesToBitsBE_bitsToFixedBytesBE msg.length _
      (by simp [xorPad, hlen])
  · simp [encryptBytes, hlen] at h

/-- Hex test vector on `encryptBytes` (`"Hi!"` XOR key, inverse, mismatch). -/
example :
    encryptBytes [0x3a, 0x0c, 0x70] [0x48, 0x69, 0x21] =
      some [0x72, 0x65, 0x51] ∧
    encryptBytes [0x3a, 0x0c, 0x70] [0x72, 0x65, 0x51] =
      some [0x48, 0x69, 0x21] ∧
    encryptBytes [0x3a, 0x0c] [0x48, 0x69, 0x21] = none := by
  decide
```

## Pillar 2: Canonical Security Game and Game-Hop Reduction
%%%
tag := "playbook-game-hop"
%%%

Next, wrap `xorPad` in the bit-level randomized stream cipher `streamEnc G` and the ideal one-time
pad `otpEnc ℓ`, and parameterize the single-challenge left-or-right experiment `lrGame` over any
cipher `enc`: at security parameter `n`, it samples one fresh seed inside `enc n`, encrypts either
`m₀ n` or `m₁ n`, and hands that single ciphertext to `D n`. Both the cipher and the concrete
three-hop bound work for arbitrary bit lengths `ℓ n` (not only multiples of 8). State advantages in
`ℝ≥0` via {name}`Game.advantage` and chain hops in `ℝ` using `Pr[e]`, `≈[ε]`,
{name}`Game.approxEq_advantage`, and {name}`Game.advantage_le_of_approxEq`. Here the middle hop is
an exact distributional equality from {name}`BitString.uniformList_map_zipWith_xor`, while the
outer hops reduce to {name}`prgRealGame` and {name}`prgIdealGame` through the explicit
distinguisher `prgReduce`:

```lean
/-- PRG stream cipher and ideal one-time pad sharing `xorPad`. -/
noncomputable def streamEnc (G : List Bool → List Bool)
    (n : ℕ) (msg : List Bool) : ProbComp (List Bool) := do
  return xorPad (G (← BitString.sampleList n)) msg

noncomputable def otpEnc (ℓ : ℕ → ℕ)
    (n : ℕ) (msg : List Bool) : ProbComp (List Bool) := do
  return xorPad (← BitString.sampleList (ℓ n)) msg

/-- Single-challenge left-or-right game and explicit PRG reduction. -/
noncomputable def lrGame (enc : ℕ → List Bool → ProbComp (List Bool))
    (D : Distinguisher) (m₀ m₁ : ℕ → List Bool)
    (b : Bool) (n : ℕ) : ProbComp Bool := do
  D n (← enc n (if b then m₁ n else m₀ n))

def prgReduce (D : Distinguisher) (m : ℕ → List Bool) : Distinguisher :=
  fun n pad => D n (xorPad pad (m n))

/-- Three-hop advantage bound in `ℝ≥0` via `Pr[e]` and `≈[ε]`:
`real(m₀) ≈[adv₀] otp(m₀) = otp(m₁) ≈[adv₁] real(m₁)`. -/
theorem advantage_lrGame_streamEnc_le (G : List Bool → List Bool)
    (ℓ : ℕ → ℕ) (D : Distinguisher) {m₀ m₁ : ℕ → List Bool} (n : ℕ)
    (h₀ : (m₀ n).length = ℓ n) (h₁ : (m₁ n).length = ℓ n) :
    Game.advantage
        (ProbComp.eval (lrGame (streamEnc G) D m₀ m₁ false n))
        (ProbComp.eval (lrGame (streamEnc G) D m₀ m₁ true n)) ≤
      Game.advantage
          (ProbComp.eval (prgRealGame G (prgReduce D m₀) n))
          (ProbComp.eval (prgIdealGame ℓ (prgReduce D m₀) n)) +
        Game.advantage
          (ProbComp.eval (prgRealGame G (prgReduce D m₁) n))
          (ProbComp.eval (prgIdealGame ℓ (prgReduce D m₁) n)) := by
  have hpad (m : List Bool) (hm : m.length = ℓ n) :
      ProbComp.eval (otpEnc ℓ n m) = BitString.uniformList (ℓ n) := by
    simpa [otpEnc, xorPad, pmf_norm, hm] using
      BitString.uniformList_map_zipWith_xor m
  refine Game.advantage_le_of_approxEq (calc
    Pr[lrGame (streamEnc G) D m₀ m₁ false n]
      = Pr[prgRealGame G (prgReduce D m₀) n] := by
          simp [lrGame, streamEnc, prgRealGame, prgReduce, pmf_norm]
    _ ≈[_] Pr[prgIdealGame ℓ (prgReduce D m₀) n] :=
        Game.approxEq_advantage _ _
    _ = Pr[lrGame (otpEnc ℓ) D m₀ m₁ false n] := by
        simp [lrGame, otpEnc, prgIdealGame, prgReduce, pmf_norm]
    _ = Pr[lrGame (otpEnc ℓ) D m₀ m₁ true n] := by
        simp [lrGame, hpad _ h₀, hpad _ h₁]
    _ = Pr[prgIdealGame ℓ (prgReduce D m₁) n] := by
        simp [lrGame, otpEnc, prgIdealGame, prgReduce, pmf_norm]
    _ ≈[_] Pr[prgRealGame G (prgReduce D m₁) n] :=
        (Game.approxEq_advantage _ _).symm
    _ = Pr[lrGame (streamEnc G) D m₀ m₁ true n] := by
        simp [lrGame, streamEnc, prgRealGame, prgReduce, pmf_norm])
```

## Pillar 3: Checked Experiment Regression Witness
%%%
tag := "playbook-negative-witness"
%%%

Before trusting a security theorem, run a negative regression check on the *exact same* raw
experiment `lrGame` to confirm that it genuinely distinguishes its `false` and `true` branches.
Replacing the PRG pad with a fixed all-zero pad (`zeroPadEnc`) turns `xorPad` into an identity test
fixture; checking equality against the fixed 3-byte (24-bit) message `"Hi!"` (`[0x48, 0x69, 0x21]`)
accepts with probability `1` on `"Hi!"` and `0` on `"Bye"` (`[0x42, 0x79, 0x65]`), yielding exact
advantage `1` and refuting {name}`Negligible` via {name}`not_negligible_const`. Note the scope of
this fixture: because {name}`PseudorandomGenerator.stretch` enforces `∀ n, n < ℓ n`, constant
24-bit message families cannot satisfy the headline length premise `∀ n, (m n).length = ℓ n` for
all `n`—this block is a concrete regression check of the raw `lrGame` experiment, while Pillar 4
states the growing-length message families admitted by the PRG theorem:

```lean
/-- All-zero-pad identity test fixture for `lrGame`, plus a concrete test. -/
def zeroPadEnc (_ : ℕ) (msg : List Bool) : ProbComp (List Bool) :=
  pure (xorPad (List.replicate msg.length false) msg)

def msgHi : ℕ → List Bool := fun _ => bytesToBitsBE [0x48, 0x69, 0x21]
def msgBye : ℕ → List Bool := fun _ => bytesToBitsBE [0x42, 0x79, 0x65]
def eqTarget (t : List Bool) : Distinguisher := fun _ ct => pure (ct == t)
def attack : Distinguisher := eqTarget (msgHi 0)

/-- Regression check of the raw `lrGame` experiment: on the fixed 24-bit
identity fixture, `zeroPadEnc` gives `Pr[false] = 1`, `Pr[true] = 0`, and
exact advantage `1`. -/
theorem advantage_lrGame_zeroPadEnc (n : ℕ) :
    Pr[lrGame zeroPadEnc attack msgHi msgBye false n] = 1 ∧
    Pr[lrGame zeroPadEnc attack msgHi msgBye true n] = 0 ∧
    Game.advantage
      (ProbComp.eval (lrGame zeroPadEnc attack msgHi msgBye false n))
      (ProbComp.eval (lrGame zeroPadEnc attack msgHi msgBye true n)) = 1 := by
  have heval (b : Bool) :
      ProbComp.eval (lrGame zeroPadEnc attack msgHi msgBye b n) =
        PMF.pure (!b) := by
    cases b
    · simpa [lrGame, zeroPadEnc, attack, eqTarget, msgHi, pmf_norm] using
        congrArg PMF.pure (by decide)
    · simpa [lrGame, zeroPadEnc, attack, eqTarget, msgHi, msgBye, pmf_norm]
        using congrArg PMF.pure (by decide)
  simp [heval, Game.advantage, Game.succProbability]

/-- Constant advantage `1` is not negligible for the fixed 24-bit fixture. -/
theorem not_negligible_zeroPadEnc :
    ¬ Negligible (fun n => Game.advantage
      (ProbComp.eval (lrGame zeroPadEnc attack msgHi msgBye false n))
      (ProbComp.eval (lrGame zeroPadEnc attack msgHi msgBye true n))) := by
  simpa [fun n => (advantage_lrGame_zeroPadEnc n).2.2] using
    not_negligible_const one_ne_zero
```

## Pillar 4: Uniform Strict-PPT Lowering and Final Assembly
%%%
tag := "playbook-ppt-lowering"
%%%

Finally, discharge the uniform strict-PPT certificates ({name}`IsPPTOn` and {name}`IsPPT`) for the
honest encryption algorithm `streamEnc G`, the game-hop reduction `prgReduce D m`, and Pillar 3's
equality test `eqTarget t` using `ppt`. Combining the concrete three-hop bound with
{name}`PseudorandomGenerator.indistinguishable` and `negligible using` then proves *one-time,
single-challenge left-or-right indistinguishability* for `streamEnc G`: for every pair of
deterministic polynomial-time message families `m₀, m₁ : ℕ → List Bool`
(`ComputableInPolyTime _ encUnary encBits`) of exact bit length `ℓ n` (not required to be
byte-aligned) and every uniform strict-PPT distinguishing test `D : Distinguisher`
(`IsPPT encBool D`) given a single ciphertext encrypted under one fresh `n`-bit seed, the
distinguishing advantage is {name}`Negligible`:

```lean
/-- Uniform strict-PPT certificates for scheme, reduction, and equality test. -/
theorem isPPTOn_streamEnc {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) :
    IsPPTOn (encProd encUnary encBits) encBits
      (fun p => streamEnc G p.1 p.2) := by
  ppt [streamEnc, xorPad]

theorem isPPT_prgReduce {D : Distinguisher} (hD : IsPPT encBool D)
    {m : ℕ → List Bool} (hm : ComputableInPolyTime m encUnary encBits) :
    IsPPT encBool (prgReduce D m) := by
  ppt [prgReduce, xorPad]

theorem isPPT_eqTarget (t : List Bool) : IsPPT encBool (eqTarget t) := by
  ppt [eqTarget]

/-- One-time single-challenge LR security against uniform strict-PPT tests
for deterministic PPT message families of bit length `ℓ n`. -/
theorem negligible_lrGame_streamEnc {G : List Bool → List Bool} {ℓ : ℕ → ℕ}
    (hG : PseudorandomGenerator G ℓ) {D : Distinguisher} (hD : IsPPT encBool D)
    {m₀ m₁ : ℕ → List Bool}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits)
    (h₀ : ∀ n, (m₀ n).length = ℓ n) (h₁ : ∀ n, (m₁ n).length = ℓ n) :
    Negligible (fun n => Game.advantage
      (ProbComp.eval (lrGame (streamEnc G) D m₀ m₁ false n))
      (ProbComp.eval (lrGame (streamEnc G) D m₀ m₁ true n))) := by
  have hred₀ := hG.indistinguishable _ (isPPT_prgReduce hD hm₀)
  have hred₁ := hG.indistinguishable _ (isPPT_prgReduce hD hm₁)
  simp only [← eval_prgRealGame, ← eval_prgIdealGame] at hred₀ hred₁
  negligible using fun n =>
    advantage_lrGame_streamEnc_le G ℓ D n (h₀ n) (h₁ n)

end Playbook
```

[assumptions]: https://github.com/cslib-community/cslib-frontier/blob/main/manual/programs-crypto-and-probability/assumptions.md
