/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.MerkleDamgard
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Crypto.Game.Order
import Mathlib.Data.List.GetD
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Target collision resistance and universal one-way hash families

A keyed hash family `H` with key-length schedule `keyLen : ℕ → ℕ` is **target collision-resistant**
(equivalently, a **universal one-way hash family**, UOWHF; [NaorYung1989], Section 2;
[BonehShoup2023], Section 8.11.2, Attack Game 8.5 and Definition 8.7; [Goldreich2004],
Section 6.4.3) if no uniform strict PPT two-stage adversary `A = (choose, find)` can win the
following game with non-negligible probability:

1. Given `1^n`, `A.choose n` selects a target input `m₀` and saved state `st` *before* the hash key
   is sampled;
2. A uniform key `k ← {0, 1}^{keyLen n}` is sampled;
3. Given `(1^n, st, k)`, `A.find n st k` outputs a candidate input `m₁`;
4. `A` wins when `m₀` and `m₁` satisfy the domain predicate `valid n`, `m₀ ≠ m₁`, and
   `H n k m₀ = H n k m₁`.

Unlike full collision resistance (`CollisionResistantOn`), where a single key `k` can be reused
across every Merkle–Damgård step, plugging a target collision-resistant compression function with
one fixed key directly into Merkle–Damgård can fail to give a target collision-resistant hash
([BonehShoup2023], Section 8.11.3, p. 340). The tree constructions adapted here use independent keys
across stages so that the reduction can compute the target compression input at a guessed stage
before receiving the challenge key at that stage ([NaorYung1989], March 13, 1995 manuscript
revision, Section 2.3; [Goldreich2004], Section 6.4.3.2, June 2003 chapter draft Constructions
6.4.24 and 6.4.26, Propositions 6.4.25 and 6.4.27).

We formalize:
1. Two-stage target-collision adversaries (`TargetCollisionFinder`, `TargetCollisionFinder.IsPPT`),
   the experiment `targetCollisionGame` with strict PPT certificates, and security predicates
   `TargetCollisionResistantOn` and `TargetCollisionResistant`, together with the zero-loss
   implication from full collision resistance (`CollisionResistantOn.targetCollisionResistantOn`).
2. Syntactic and plain polynomial-time bundled interfaces `KeyedCompressionFamily` (`2M(n) → M(n)`
   under `keyLen n`-bit keys with `n ≤ M(n)`) and `KeyedHashFamily` (unrestricted bit-string inputs
   under `keyLen n`-bit keys with `n ≤ digestLen n`), allowing polynomial key and digest schedules,
   plus bridges from `CompressionFamily` and `HashFamily`.
3. Level-keyed binary-tree + length-block domain extension (`uowhfTreeHash`), stretching any
   target collision-resistant `KeyedCompressionFamily` to an unrestricted target collision-resistant
   `KeyedHashFamily` on all `List Bool` using `(n + 1) * keyLen n`-bit keys
   (`KeyedCompressionFamily.treeHash`, `KeyedCompressionFamily.targetCollisionResistant_treeHash`).

### Source mapping and finite-parameter boundary

Whereas [BonehShoup2023], Section 8.11.3 (pp. 339–340, Fig. 8.15 and Theorem 8.13) presents a linear
chain that reuses one compression key `k₁` at every step and XORs one of `1 + log₂ L` masks
`k₂[ν(i)]` into the chaining value, so that its key is logarithmic in the message length (and
mentions a tree-based alternative with logarithmic-size keys on p. 340), and the Naor–Yung (1995
revision, Section 2.3) and Goldreich (June 2003 draft, Section 6.4.3.2) tree constructions hash
fixed-length block sequences before composing with length disambiguation, `uowhfTreeHash` adapts
level-keyed binary-tree hashing into a single total function on `List Bool`:
* `uowhfLeaves` encodes each bit of `msg` as a zero-padded `M`-bit leaf block (`[0^M]` when
  `msg = []`), where `M = blockLen n` satisfies `n ≤ M`;
* `uowhfTreeLevels` folds `n` fixed binary-tree halving levels under independent subkeys
  `k_0, ..., k_{n-1}`, and `top.headD []` selects the first resulting block;
* a final `(n + 1)`-st compression under `k_n` combines that block with
  `BitString.lowBits M msg.length` (`msg.length mod 2^M`).

At any fixed parameter `n`, messages with `msg.length > 2 ^ n` exceed the `n`-level tree capacity:
`top` has multiple blocks and `top.headD []` discards the extra roots (for example, at `n = 1`,
`[false, false, false]` and `[false, false, true]` produce identical digests for every `h`, `K`,
`keyLen`, and `blockLen`). The arbitrary-input security theorem
`KeyedCompressionFamily.targetCollisionResistant_treeHash` holds asymptotically because strict-PPT
admissibility bounds the output lengths of both `adversary.choose` and `adversary.find` by
polynomials in `n`; for all sufficiently large `n`, every supported `m₀` and `m₁` satisfies
`length < 2 ^ n ≤ 2 ^ M`, within the injective tree and length-block regime where `top` is a
singleton and `lowBits M` records `msg.length` injectively.

## Main definitions

* `Cslib.Crypto.TargetCollisionFinder`, `Cslib.Crypto.TargetCollisionFinder.IsPPT`: two-stage
  target-collision adversaries and uniform strict PPT admissibility.
* `Cslib.Crypto.tcrToCollisionFinder`: collapse a two-stage `TargetCollisionFinder` into a
  single-stage `CollisionFinder`.
* `Cslib.Crypto.targetCollisionGame`, `Cslib.Crypto.TargetCollisionResistantOn`,
  `Cslib.Crypto.TargetCollisionResistant`: two-stage target-collision game and security predicates.
* `Cslib.Crypto.KeyedCompressionFamily`, `Cslib.Crypto.KeyedHashFamily`: keyed compression and
  unrestricted hash families with polynomial key/digest schedules.
* `Cslib.Crypto.uowhfLeaves`, `Cslib.Crypto.uowhfPairInput`, `Cslib.Crypto.uowhfTreeStep`,
  `Cslib.Crypto.uowhfTreeLevels`, `Cslib.Crypto.uowhfTreeHash`: level-keyed binary-tree +
  length-block domain extension.
* `Cslib.Crypto.uowhfCandidateInput`, `Cslib.Crypto.UowhfTreeState`,
  `Cslib.Crypto.encUowhfTreeState`, `Cslib.Crypto.uowhfTreeStateDecoder`,
  `Cslib.Crypto.uowhfTreeAdversary`: node compression-input extractor, saved-state codec, and
  two-stage planted-subkey reduction.

## Main results

* `Cslib.Crypto.isPPTOn_targetCollisionGame`, `Cslib.Crypto.isPPT_targetCollisionGame`: strict PPT
  certificates for `targetCollisionGame`.
* `Cslib.Crypto.isPPT_tcrToCollisionFinder`,
  `Cslib.Crypto.eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder`: strict PPT
  certificate and exact `PMF` identity for `tcrToCollisionFinder`.
* `Cslib.Crypto.CollisionResistantOn.targetCollisionResistantOn`: full collision resistance implies
  target collision resistance with identical game success probability.
* `Cslib.Crypto.computableInPolyTime_uowhfTreeHash`: plain polynomial-time evaluation of
  `uowhfTreeHash`.
* `Cslib.Crypto.exists_uowhfCandidateInput_collision`: deterministic extraction of a colliding
  `2M`-bit compression pair at some level `i ≤ n` and pair index `j < B`.
* `Cslib.Crypto.succProbability_targetCollisionGame_uowhfTreeHash_le`: concrete security bound for
  `uowhfTreeHash` with multiplicative loss `dyadicSize ((n + 1) * maxBlocks n)`.
* `Cslib.Crypto.KeyedCompressionFamily.targetCollisionResistant_treeHash`: any target
  collision-resistant `KeyedCompressionFamily` extends to an unrestricted target
  collision-resistant `KeyedHashFamily` on `List Bool`.

## References

* [M. Naor, M. Yung, *Universal One-Way Hash Functions and their Cryptographic
  Applications*][NaorYung1989], Section 2 (and Section 2.3 of the March 13, 1995 manuscript
  revision).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 8.11.2–8.11.3 (pp. 337–340).
* [O. Goldreich, *Foundations of Cryptography: Volume 2, Basic Applications*][Goldreich2004],
  Sections 6.4.3 and 6.4.3.2 (Constructions 6.4.24 and 6.4.26, Propositions 6.4.25 and 6.4.27 in
  the June 2003 chapter draft).
-/

public section

namespace Cslib.Crypto

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Two-stage target collision resistance ([NaorYung1989], Section 2) -/

/-- A two-stage target-collision adversary ([NaorYung1989], Section 2; [BonehShoup2023],
Section 8.11.2, Attack Game 8.5 and Definition 8.7; [Goldreich2004], Section 6.4.3): `choose`
selects a target message and saved state from `1^n` before the hash key is sampled, and `find`
produces a second message after receiving the sampled key. -/
structure TargetCollisionFinder where
  /-- Select `(m₀, state)` given unary `n` before the hash key is chosen. -/
  choose : ℕ → ProbComp (List Bool × List Bool)
  /-- Given unary `n`, saved `state`, and sampled hash `key`, output a candidate `m₁`. -/
  find : ℕ → List Bool → List Bool → ProbComp (List Bool)

/-- Uniform strict PPT admissibility for both stages of a `TargetCollisionFinder`, charging the full
saved-state word passed from `choose` to `find`. -/
structure TargetCollisionFinder.IsPPT (adversary : TargetCollisionFinder) : Prop where
  /-- Target selection is uniform strict PPT on unary `n`. -/
  choose : IsPPTOn encUnary (encProd encBits encBits) adversary.choose
  /-- Second-preimage search is uniform strict PPT on `(1^n, state, key)`. -/
  find : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
    (fun ⟨n, state, key⟩ => adversary.find n state key)

/-- The two-stage target-collision experiment ([NaorYung1989], Section 2; [BonehShoup2023],
Section 8.11.2, Attack Game 8.5): run `adversary.choose n` to obtain `(m₀, state)`, sample a
uniform `keyLen n`-bit key `k`, run `adversary.find n state k` to obtain `m₁`, and accept iff
`isCollision (H n) valid n k choice.1 m₁` holds. -/
@[expose]
noncomputable def targetCollisionGame
    (keyLen : ℕ → ℕ) (H : ℕ → List Bool → List Bool → List Bool)
    (valid : ℕ → List Bool → Bool)
    (adversary : TargetCollisionFinder) (n : ℕ) : ProbComp Bool := do
  let choice ← adversary.choose n
  let k ← BitString.sampleList (keyLen n)
  let m₁ ← adversary.find n choice.2 k
  return isCollision (H n) valid n k choice.1 m₁

/-- Run the complete target-collision experiment in uniform strict PPT on unary `n`. -/
@[program_certificate]
theorem isPPTOn_targetCollisionGame
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {adversary : TargetCollisionFinder}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hH : ComputableInPolyTime (fun ⟨n, k, msg⟩ => H n k msg)
      (encKeyedInput encBits) encBits)
    (hvalid : ComputableInPolyTime (fun ⟨n, msg⟩ => valid n msg)
      (encProd encUnary encBits) encBool)
    (ha : adversary.IsPPT) :
    IsPPTOn encUnary encBool (targetCollisionGame keyLen H valid adversary) := by
  have ⟨hchoose, hfind⟩ := ha
  ppt [targetCollisionGame, isCollision]

/-- The target-collision experiment is uniformly strict PPT, independently of unused auxiliary
input. -/
@[program_certificate]
theorem isPPT_targetCollisionGame
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {adversary : TargetCollisionFinder}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hH : ComputableInPolyTime (fun ⟨n, k, msg⟩ => H n k msg)
      (encKeyedInput encBits) encBits)
    (hvalid : ComputableInPolyTime (fun ⟨n, msg⟩ => valid n msg)
      (encProd encUnary encBits) encBool)
    (ha : adversary.IsPPT) :
    IsPPT encBool (fun n _ => targetCollisionGame keyLen H valid adversary n) :=
  ((isPPTOn_targetCollisionGame hkeyLen hH hvalid ha).preprocess
    (ComputableInPolyTime.fst _ _)).isPPT

/-- Target collision resistance (universal one-wayness) of `H` with key-length schedule `keyLen` on
`valid` against every uniform strict PPT `TargetCollisionFinder` ([NaorYung1989], Section 2;
[BonehShoup2023], Section 8.11.2, Definition 8.7; [Goldreich2004], Section 6.4.3). -/
@[expose]
def TargetCollisionResistantOn
    (keyLen : ℕ → ℕ) (H : ℕ → List Bool → List Bool → List Bool)
    (valid : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (targetCollisionGame keyLen H valid adversary n))
    (fun _ _ => PMF.pure false)
    TargetCollisionFinder.IsPPT

/-- Unrestricted target collision resistance on all bit strings `List Bool`:
`TargetCollisionResistantOn` with every word valid. This is [BonehShoup2023], Attack Game 8.5 and
Definition 8.7 (pp. 337–338) for the keyed hash `H n` with uniform `keyLen n`-bit keys, against
uniform strict PPT two-stage adversaries. -/
abbrev TargetCollisionResistant
    (keyLen : ℕ → ℕ) (H : ℕ → List Bool → List Bool → List Bool) : Prop :=
  TargetCollisionResistantOn keyLen H (fun _ _ => true)

/-- Target collision resistance gives negligible success probability in `targetCollisionGame` for
every strict PPT `TargetCollisionFinder`. -/
theorem TargetCollisionResistantOn.negligible
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    (h : TargetCollisionResistantOn keyLen H valid)
    (adversary : TargetCollisionFinder) (hPPT : adversary.IsPPT) :
    Negligible
      (fun n => Game.succProbability
        (ProbComp.eval (targetCollisionGame keyLen H valid adversary n))) := by
  simpa only [Game.advantage_pure_false] using h adversary hPPT

/-- Establish `TargetCollisionResistantOn` by bounding every strict PPT adversary's success
probability. -/
theorem TargetCollisionResistantOn.of_negligible
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    (h : ∀ adversary : TargetCollisionFinder, adversary.IsPPT →
      Negligible
        (fun n => Game.succProbability
          (ProbComp.eval (targetCollisionGame keyLen H valid adversary n)))) :
    TargetCollisionResistantOn keyLen H valid := by
  intro adversary hPPT
  simpa only [Game.advantage_pure_false] using h adversary hPPT

/-- Restricting the valid input domain preserves target collision resistance. -/
theorem TargetCollisionResistantOn.mono
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid₁ valid₂ : ℕ → List Bool → Bool}
    (hTCR : TargetCollisionResistantOn keyLen H valid₂)
    (hsub : ∀ᶠ n in Filter.atTop, ∀ m, valid₁ n m = true → valid₂ n m = true) :
    TargetCollisionResistantOn keyLen H valid₁ := by
  apply TargetCollisionResistantOn.of_negligible
  intro adversary hadversary
  refine negligible_of_eventually_le (hTCR.negligible adversary hadversary) ?_
  filter_upwards [hsub] with n hn
  refine Game.succProbability_mono ?_
  simp only [targetCollisionGame, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun choice _ =>
    PMF.bind_apply_mono_on_support _ _ fun k _ =>
      PMF.bind_apply_mono_on_support _ _ fun m₁ _ => ?_
  by_cases hcol : isCollision (H n) valid₁ n k choice.1 m₁ = true
  · obtain ⟨h1, h2, hne, hh⟩ := isCollision_eq_true_iff.mp hcol
    rw [hcol, isCollision_eq_true_iff.mpr ⟨hn choice.1 h1, hn m₁ h2, hne, hh⟩]
  · simp [hcol]

/-- **Finding target collisions with probability bounded away from zero refutes
`TargetCollisionResistantOn`**: a strict PPT adversary whose success probability is at least a fixed
`c > 0` at every security parameter. -/
theorem not_targetCollisionResistantOn_of_le_succProbability
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {c : ℝ≥0} (hc : c ≠ 0)
    (adversary : TargetCollisionFinder) (hPPT : adversary.IsPPT)
    (h : ∀ n, c ≤ Game.succProbability
      (ProbComp.eval (targetCollisionGame keyLen H valid adversary n))) :
    ¬ TargetCollisionResistantOn keyLen H valid :=
  fun hTCR => not_negligible_const hc (negligible_of_le (hTCR.negligible adversary hPPT) h)

/-- Collapse a two-stage `TargetCollisionFinder` into a single-stage `CollisionFinder` by running
`adversary.choose n` and `adversary.find n state key` sequentially. -/
@[expose]
noncomputable def tcrToCollisionFinder (adversary : TargetCollisionFinder) : CollisionFinder :=
  fun n k => do
    let choice ← adversary.choose n
    let m₁ ← adversary.find n choice.2 k
    return (choice.1, m₁)

/-- `tcrToCollisionFinder adversary` is uniform strict PPT whenever `adversary` is PPT. -/
@[program_certificate]
theorem isPPT_tcrToCollisionFinder {adversary : TargetCollisionFinder}
    (ha : adversary.IsPPT) :
    IsPPT (encProd encBits encBits) (tcrToCollisionFinder adversary) := by
  have ⟨hchoose, hfind⟩ := ha
  ppt [tcrToCollisionFinder]

/-- Exact `PMF` identity between `targetCollisionGame` on `adversary` and `collisionGame` on
`tcrToCollisionFinder adversary`, since `adversary.choose n` is independent of
`BitString.sampleList (keyLen n)` (`PMF.bind_comm`). -/
theorem eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder
    (H : List Bool → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (adversary : TargetCollisionFinder) (n : ℕ) :
    ProbComp.eval (targetCollisionGame id (fun _ k msg => H k msg) valid adversary n) =
      ProbComp.eval (collisionGame H valid (tcrToCollisionFinder adversary) n) := by
  simp only [targetCollisionGame, collisionGame, tcrToCollisionFinder, id_eq, pmf_norm]
  exact PMF.bind_comm _ _ _

/-- **Full collision resistance implies target collision resistance**: running both stages of a
`TargetCollisionFinder` inside `tcrToCollisionFinder adversary` produces the exact same game
distribution, since `adversary.choose n` is independent of `BitString.sampleList n`. -/
theorem CollisionResistantOn.targetCollisionResistantOn
    {H : List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    (hCR : CollisionResistantOn H valid) :
    TargetCollisionResistantOn id (fun _ k msg => H k msg) valid := by
  apply TargetCollisionResistantOn.of_negligible
  intro adversary hadversary
  simpa only [eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder] using
    hCR.negligible (tcrToCollisionFinder adversary) (isPPT_tcrToCollisionFinder hadversary)

/-! ### Bundled keyed compression and hash families -/

/-- A uniform keyed `2 * blockLen n → blockLen n` compression family with plain polynomial-time key
length, block length, and evaluation, satisfying `n ≤ blockLen n` so `n`-bit lengths embed
injectively into `blockLen n`-bit blocks. -/
structure KeyedCompressionFamily where
  /-- Key bit-length at security parameter `n`. -/
  keyLen : ℕ → ℕ
  /-- Output (and half-input) block bit-length at security parameter `n`. -/
  blockLen : ℕ → ℕ
  /-- Keyed compression evaluator `eval n k x`. -/
  eval : ℕ → List Bool → List Bool → List Bool
  /-- Key length is computable in plain polynomial time from unary `n`. -/
  keyLen_polyTime : ComputableInPolyTime keyLen encUnary encUnary
  /-- Block length is computable in plain polynomial time from unary `n`. -/
  blockLen_polyTime : ComputableInPolyTime blockLen encUnary encUnary
  /-- Compression is computable in plain polynomial time on `(1^n, k, x)`. -/
  polyTime : ComputableInPolyTime
    (fun ⟨n, k, x⟩ => eval n k x)
    (encKeyedInput encBits) encBits
  /-- Block length is at least `n` at security parameter `n`. -/
  le_blockLen : ∀ n, n ≤ blockLen n
  /-- Compressing a `2 * blockLen n`-bit input under a `keyLen n`-bit key produces a
  `blockLen n`-bit output. -/
  length_eq : ∀ n k x, k.length = keyLen n → x.length = 2 * blockLen n →
    (eval n k x).length = blockLen n

namespace KeyedCompressionFamily

attribute [program_certificate] keyLen_polyTime blockLen_polyTime polyTime

/-- Valid `2 * C.blockLen n`-bit compression inputs for `C` at security parameter `n`. -/
@[expose]
def validInput (C : KeyedCompressionFamily) (n : ℕ) (x : List Bool) : Bool :=
  x.length == 2 * C.blockLen n

@[simp]
theorem validInput_eq_true_iff (C : KeyedCompressionFamily) {n : ℕ} {x : List Bool} :
    C.validInput n x = true ↔ x.length = 2 * C.blockLen n :=
  beq_iff_eq

/-- Testing `C.validInput` is computable in plain polynomial time. -/
@[program_certificate]
theorem computableInPolyTime_validInput (C : KeyedCompressionFamily) :
    ComputableInPolyTime (fun ⟨n, x⟩ => C.validInput n x)
      (encProd encUnary encBits) encBool := by
  have := C.blockLen_polyTime
  polytime [validInput]

/-- Target collision resistance (UOWHF compression security) of `C` on `2 * C.blockLen n`-bit
inputs: [BonehShoup2023], Attack Game 8.5 and Definition 8.7 (pp. 337–338) for `C.eval n` with
uniform `C.keyLen n`-bit keys and message space the `2 * C.blockLen n`-bit words, against uniform
strict PPT two-stage adversaries. -/
@[expose]
def TargetCollisionResistant (C : KeyedCompressionFamily) : Prop :=
  TargetCollisionResistantOn C.keyLen C.eval C.validInput

end KeyedCompressionFamily

/-- A uniform keyed hash family on arbitrary-length bit strings `List Bool`, with plain
polynomial-time key length, digest length, and evaluation, satisfying `n ≤ digestLen n`. -/
structure KeyedHashFamily where
  /-- Key bit-length at security parameter `n`. -/
  keyLen : ℕ → ℕ
  /-- Digest bit-length at security parameter `n`. -/
  digestLen : ℕ → ℕ
  /-- Keyed hash evaluator `eval n k msg`. -/
  eval : ℕ → List Bool → List Bool → List Bool
  /-- Key length is computable in plain polynomial time from unary `n`. -/
  keyLen_polyTime : ComputableInPolyTime keyLen encUnary encUnary
  /-- Digest length is computable in plain polynomial time from unary `n`. -/
  digestLen_polyTime : ComputableInPolyTime digestLen encUnary encUnary
  /-- Hashing is computable in plain polynomial time on `(1^n, k, msg)`. -/
  polyTime : ComputableInPolyTime
    (fun ⟨n, k, msg⟩ => eval n k msg)
    (encKeyedInput encBits) encBits
  /-- Digest length is at least `n` at security parameter `n`. -/
  le_digestLen : ∀ n, n ≤ digestLen n
  /-- Hashing any message under a `keyLen n`-bit key produces a `digestLen n`-bit digest. -/
  length_eq : ∀ n k msg, k.length = keyLen n → (eval n k msg).length = digestLen n

namespace KeyedHashFamily

attribute [program_certificate] keyLen_polyTime digestLen_polyTime polyTime

/-- Unrestricted target collision resistance (universal one-wayness) of `H` on all `List Bool`:
[BonehShoup2023], Attack Game 8.5 and Definition 8.7 (pp. 337–338) for `H.eval n` with uniform
`H.keyLen n`-bit keys and every word a message, against uniform strict PPT two-stage
adversaries. -/
@[expose]
def TargetCollisionResistant (H : KeyedHashFamily) : Prop :=
  Cslib.Crypto.TargetCollisionResistant H.keyLen H.eval

end KeyedHashFamily

/-- View a `2n → n` collision-resistant `CompressionFamily` as a `KeyedCompressionFamily` with
`keyLen = id` and `blockLen = id`. -/
@[expose]
def CompressionFamily.toKeyedCompressionFamily
    {h : List Bool → List Bool → List Bool} (hh : CompressionFamily h) :
    KeyedCompressionFamily where
  keyLen := id
  blockLen := id
  eval := fun _ k x => h k x
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := ComputableInPolyTime.id'
  polyTime := hh.polyTime.comp (ComputableInPolyTime.snd _ _)
  le_blockLen := fun _ => le_rfl
  length_eq := fun _ k x hk hx => (hh.length_eq k x (by rw [id_eq] at hk hx; omega)).trans hk

/-- Every `CompressionFamily` is target collision-resistant on `2n`-bit inputs. -/
theorem CompressionFamily.targetCollisionResistant_toKeyedCompressionFamily
    {h : List Bool → List Bool → List Bool} (hh : CompressionFamily h) :
    hh.toKeyedCompressionFamily.TargetCollisionResistant :=
  hh.collisionResistant.targetCollisionResistantOn

/-- View an unrestricted `HashFamily` as a `KeyedHashFamily` with `keyLen = id` and
`digestLen = id`. -/
@[expose]
def HashFamily.toKeyedHashFamily
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    KeyedHashFamily where
  keyLen := id
  digestLen := id
  eval := fun _ k msg => H k msg
  keyLen_polyTime := ComputableInPolyTime.id'
  digestLen_polyTime := ComputableInPolyTime.id'
  polyTime := hH.polyTime.comp (ComputableInPolyTime.snd _ _)
  le_digestLen := fun _ => le_rfl
  length_eq := fun _ k msg hk => (hH.length_eq k msg).trans hk

/-- Every `HashFamily` is unrestrictedly target collision-resistant on `List Bool`. -/
theorem HashFamily.targetCollisionResistant_toKeyedHashFamily
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    hH.toKeyedHashFamily.TargetCollisionResistant :=
  hH.collisionResistant.targetCollisionResistantOn

/-! ### Level-keyed binary-tree + length-block domain extension -/

/-- Encode `msg` into a nonempty list of `M`-bit leaf blocks: `[0^M]` when `msg` is empty, and one
`M`-bit block `padOrTake M [b]` (`b :: 0^{M-1}` for `M ≥ 1`) per bit `b` of `msg` otherwise. -/
@[expose]
def uowhfLeaves (M : ℕ) (msg : List Bool) : List (List Bool) :=
  if msg.isEmpty then [List.replicate M false]
  else (List.range msg.length).map (fun i => padOrTake M [msg.getD i false])

theorem uowhfLeaves_ne_nil (M : ℕ) (msg : List Bool) : uowhfLeaves M msg ≠ [] :=
  List.ne_nil_of_length_pos <| by
    cases msg <;> simp only [uowhfLeaves, List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte, List.length_map, List.length_range, List.length_cons, Nat.succ_pos]

theorem length_uowhfLeaves (M : ℕ) (msg : List Bool) :
    (uowhfLeaves M msg).length = max 1 msg.length := by
  cases msg <;> simp [uowhfLeaves]

theorem length_mem_uowhfLeaves {M : ℕ} {msg : List Bool} {w : List Bool}
    (hw : w ∈ uowhfLeaves M msg) : w.length = M := by
  unfold uowhfLeaves at hw
  split_ifs at hw
  · simp_all
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; exact length_padOrTake M _

theorem uowhfLeaves_injective_of_length_eq {M : ℕ} (hM : 1 ≤ M) {m₀ m₁ : List Bool}
    (hlen : m₀.length = m₁.length) (heq : uowhfLeaves M m₀ = uowhfLeaves M m₁) :
    m₀ = m₁ := by
  by_cases hnil : m₀ = []
  · subst hnil
    exact (List.length_eq_zero_iff.mp hlen.symm).symm
  · have hpos : 0 < m₀.length := List.length_pos_iff.mpr hnil
    have hnil₁ : m₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine List.ext_getElem hlen fun idx h₀ h₁ => ?_
    simp only [uowhfLeaves, List.isEmpty_iff.not.mpr hnil, List.isEmpty_iff.not.mpr hnil₁,
      Bool.false_eq_true, ↓reduceIte, hlen] at heq
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    simpa [padOrTake, List.getElem?_eq_getElem, h₀, h₁, List.getD_eq_getElem] using
      congrArg (fun l => (l[idx]?).map (·.headD false)) heq

@[program_certificate]
theorem computableInPolyTime_uowhfLeaves :
    ComputableInPolyTime (fun ⟨M, msg⟩ => uowhfLeaves M msg)
      (encProd encUnary encBits) (encList encBits) := by
  polytime [uowhfLeaves]

/-- Concatenate the `2 * j`-th and `(2 * j + 1)`-st blocks of `level`, normalizing each to exact
width `M` via `padOrTake M` (defaulting missing odd-tail blocks to `0^M`). -/
@[expose]
def uowhfPairInput (M : ℕ) (level : List (List Bool)) (j : ℕ) : List Bool :=
  padOrTake M (level.getD (2 * j) []) ++ padOrTake M (level.getD (2 * j + 1) [])

@[simp]
theorem length_uowhfPairInput (M : ℕ) (level : List (List Bool)) (j : ℕ) :
    (uowhfPairInput M level j).length = 2 * M := by
  simp only [uowhfPairInput, List.length_append, length_padOrTake]; omega

@[program_certificate, fun_prop]
theorem computableInPolyTime_uowhfPairInput
    {γ : Type} {encIn : γ ↪ List Bool}
    {M j : γ → ℕ} {level : γ → List (List Bool)}
    (hM : ComputableInPolyTime M encIn encUnary)
    (hlevel : ComputableInPolyTime level encIn (encList encBits))
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => uowhfPairInput (M a) (level a) (j a)) encIn encBits := by
  polytime [uowhfPairInput]

/-- Compress one level of the binary hash tree under subkey `k`: keep `level` unchanged if it has at
most one block, and otherwise compress each adjacent pair into an `M`-bit block. -/
@[expose]
def uowhfTreeStep (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M : ℕ) (k : List Bool) (level : List (List Bool)) : List (List Bool) :=
  if level.length ≤ 1 then level
  else (List.range ((level.length + 1) / 2)).map (fun j =>
    padOrTake M (h n (padOrTake κ k) (uowhfPairInput M level j)))

theorem length_uowhfTreeStep (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M : ℕ) (k : List Bool) (level : List (List Bool)) :
    (uowhfTreeStep h n κ M k level).length =
      if level.length ≤ 1 then level.length else (level.length + 1) / 2 := by
  unfold uowhfTreeStep
  split_ifs <;> simp

private theorem length_uowhfTreeStep_le (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M : ℕ) (k : List Bool) (level : List (List Bool)) :
    (uowhfTreeStep h n κ M k level).length ≤ level.length := by
  rw [length_uowhfTreeStep]; split_ifs <;> omega

private theorem uowhfTreeStep_ne_nil (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M : ℕ) (k : List Bool) {level : List (List Bool)} (hne : level ≠ []) :
    uowhfTreeStep h n κ M k level ≠ [] := by
  have hpos : 1 ≤ level.length := List.length_pos_iff.mpr hne
  rw [← List.length_pos_iff, length_uowhfTreeStep]; split_ifs <;> omega

/-- Fold `uowhfTreeStep` across a list of level subkeys `keys`. -/
@[expose]
def uowhfTreeLevels (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M : ℕ) (keys : List (List Bool)) (init : List (List Bool)) : List (List Bool) :=
  keys.foldl (fun level k => uowhfTreeStep h n κ M k level) init

@[simp]
theorem uowhfTreeLevels_nil (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M : ℕ) (init : List (List Bool)) :
    uowhfTreeLevels h n κ M [] init = init := rfl

theorem uowhfTreeLevels_append (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M : ℕ) (ks₁ ks₂ : List (List Bool)) (init : List (List Bool)) :
    uowhfTreeLevels h n κ M (ks₁ ++ ks₂) init =
      uowhfTreeLevels h n κ M ks₂ (uowhfTreeLevels h n κ M ks₁ init) :=
  List.foldl_append

private theorem length_uowhfTreeLevels_le (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M : ℕ) (keys : List (List Bool)) (init : List (List Bool)) :
    (uowhfTreeLevels h n κ M keys init).length ≤ init.length := by
  induction keys generalizing init with
  | nil => exact le_rfl
  | cons k ks ih => exact (ih _).trans (length_uowhfTreeStep_le h n κ M k init)

private theorem forall_mem_uowhfTreeLevels {h : ℕ → List Bool → List Bool → List Bool}
    {n κ M : ℕ} {P : List Bool → Prop} (hpad : ∀ w, P (padOrTake M w))
    (keys : List (List Bool)) {init : List (List Bool)}
    (hinit : ∀ w ∈ init, P w) {w : List Bool}
    (hw : w ∈ uowhfTreeLevels h n κ M keys init) : P w := by
  induction keys generalizing init with
  | nil => exact hinit w hw
  | cons k ks ih =>
    refine ih (fun u hu => ?_) hw
    dsimp only at hu
    unfold uowhfTreeStep at hu
    split_ifs at hu
    · exact hinit u hu
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      exact hpad _

private theorem length_uowhfTreeLevels_eq_of_length_eq (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M : ℕ) (keys : List (List Bool)) {init₀ init₁ : List (List Bool)}
    (hlen : init₀.length = init₁.length) :
    (uowhfTreeLevels h n κ M keys init₀).length =
      (uowhfTreeLevels h n κ M keys init₁).length := by
  induction keys generalizing init₀ init₁ with
  | nil => exact hlen
  | cons k ks ih => exact ih (by rw [length_uowhfTreeStep, length_uowhfTreeStep, hlen])

/-- After `keys.length` tree-compression levels, any nonempty leaf list of length at most
`2 ^ keys.length` collapses to a single root block. -/
theorem length_uowhfTreeLevels_eq_one (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M : ℕ) (keys : List (List Bool)) {init : List (List Bool)}
    (hne : init ≠ []) (hle : init.length ≤ 2 ^ keys.length) :
    (uowhfTreeLevels h n κ M keys init).length = 1 := by
  induction keys generalizing init with
  | nil => exact le_antisymm (by simpa using hle) (List.length_pos_iff.mpr hne)
  | cons k ks ih =>
    refine ih (uowhfTreeStep_ne_nil h n κ M k hne) ?_
    rw [length_uowhfTreeStep]
    split_ifs <;> simp_all [Nat.pow_succ] <;> omega

/-- Folding `uowhfTreeStep` is computable in plain polynomial time whenever `h` and the parameters
are computable in plain polynomial time. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_uowhfTreeLevels
    {h : ℕ → List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun ⟨n, k, x⟩ => h n k x)
      (encKeyedInput encBits) encBits)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n κ M : γ → ℕ} {keys init : γ → List (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hM : ComputableInPolyTime M encIn encUnary)
    (hkeys : ComputableInPolyTime keys encIn (encList encBits))
    (hinit : ComputableInPolyTime init encIn (encList encBits)) :
    ComputableInPolyTime
      (fun a => uowhfTreeLevels h (n a) (κ a) (M a) (keys a) (init a))
      encIn (encList encBits) := by
  let EPar := encProd encUnary (encProd encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × List (List Bool)) × List Bool =>
        uowhfTreeStep h q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 q.1.2)
      (encProd (encProd EPar (encList encBits)) encBits) (encList encBits) := by
    polytime [uowhfTreeStep]
  let initLen (a : γ) : ℕ := (encList encBits (init a)).length
  refine ComputableInPolyTime.foldlWith_inv (encA := encBits) (encL := encList encBits)
    (encP := EPar) (encB := encList encBits) (par := fun a => (n a, κ a, M a))
    (step := fun par level k => uowhfTreeStep h par.1 par.2.1 par.2.2 k level)
    (hn.prod (hκ.prod hM)) hkeys hinit hstep
    (inv := fun a state =>
      state.length ≤ initLen a ∧ ∀ w ∈ state, w.length ≤ M a + initLen a)
    (fun _ => ⟨SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) _,
      fun u hu =>
        (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits) _ u hu).trans
          (Nat.le_add_left _ _)⟩)
    (fun a state k _ hinv => ⟨(length_uowhfTreeStep_le _ _ _ _ _ _).trans hinv.1,
      fun w hw => forall_mem_uowhfTreeLevels
        (fun _ => (Nat.le_of_eq (length_padOrTake _ _)).trans (Nat.le_add_right _ _))
        [k] hinv.2 hw⟩)
    (by growth_poly)
    (fun _ _ hinv => length_encList_le_mul encBits hinv.1 hinv.2)

/-- **Level-keyed binary-tree + length-block hash**: total fixed-depth adaptation of level-keyed
tree hashing ([NaorYung1989], 1995 revision, Section 2.3; [Goldreich2004], Section 6.4.3.2, June
2003 draft Constructions 6.4.24 and 6.4.26; cf. [BonehShoup2023], Section 8.11.3, p. 340). Split `K`
into `n` level subkeys `k_0, ..., k_{n-1}` plus one final subkey `k_n` of width `keyLen n`, fold
`uowhfTreeStep` across `k_0, ..., k_{n-1}` starting from the one-bit-per-leaf encoding
`uowhfLeaves (blockLen n) msg`, take `root := padOrTake (blockLen n) (top.headD [])`, and compress
`root ++ BitString.lowBits (blockLen n) msg.length` (`msg.length mod 2^{blockLen n}`) under `k_n`.

At fixed `n`, messages with `msg.length > 2 ^ n` leave multiple blocks in `top` and `top.headD []`
discards the extra roots; for `msg.length < 2 ^ n ≤ 2 ^ blockLen n`, `top` is a singleton and
`lowBits` records `msg.length` injectively. -/
@[expose]
def uowhfTreeHash (h : ℕ → List Bool → List Bool → List Bool)
    (keyLen blockLen : ℕ → ℕ) (n : ℕ) (K msg : List Bool) : List Bool :=
  let κ := keyLen n
  let M := blockLen n
  let treeKeys := BitString.listRows n κ K
  let finalKey := BitString.listRow κ n K
  let top := uowhfTreeLevels h n κ M treeKeys (uowhfLeaves M msg)
  let root := padOrTake M (top.headD [])
  padOrTake M (h n finalKey (root ++ BitString.lowBits M msg.length))

@[simp]
theorem length_uowhfTreeHash (h : ℕ → List Bool → List Bool → List Bool)
    (keyLen blockLen : ℕ → ℕ) (n : ℕ) (K msg : List Bool) :
    (uowhfTreeHash h keyLen blockLen n K msg).length = blockLen n :=
  length_padOrTake (blockLen n) _

/-- Evaluating `uowhfTreeHash` is computable in plain polynomial time on `(1^n, K, msg)`. -/
@[program_certificate]
theorem computableInPolyTime_uowhfTreeHash
    {h : ℕ → List Bool → List Bool → List Bool} {keyLen blockLen : ℕ → ℕ}
    (hh : ComputableInPolyTime (fun ⟨n, k, x⟩ => h n k x)
      (encKeyedInput encBits) encBits)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hblockLen : ComputableInPolyTime blockLen encUnary encUnary) :
    ComputableInPolyTime
      (fun ⟨n, K, msg⟩ => uowhfTreeHash h keyLen blockLen n K msg)
      (encKeyedInput encBits) encBits := by
  polytime [uowhfTreeHash]

/-- Candidate `2 * M`-bit compression input fed to subkey `i` (`0 ≤ i ≤ n`) at pair index `j`
during evaluation of `uowhfTreeHash` on `msg`, using only the prefix `front` containing subkeys
`< i`. -/
@[expose]
def uowhfCandidateInput (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M i j : ℕ) (front msg : List Bool) : List Bool :=
  if i < n then
    let level := uowhfTreeLevels h n κ M (BitString.listRows i κ front) (uowhfLeaves M msg)
    uowhfPairInput M level j
  else
    let top := uowhfTreeLevels h n κ M (BitString.listRows n κ front) (uowhfLeaves M msg)
    padOrTake M (top.headD []) ++ BitString.lowBits M msg.length

@[simp]
theorem length_uowhfCandidateInput (h : ℕ → List Bool → List Bool → List Bool)
    (n κ M i j : ℕ) (front msg : List Bool) :
    (uowhfCandidateInput h n κ M i j front msg).length = 2 * M := by
  unfold uowhfCandidateInput
  split_ifs
  · exact length_uowhfPairInput M _ j
  · simp only [List.length_append, length_padOrTake, BitString.length_lowBits]; omega

@[program_certificate, fun_prop]
theorem computableInPolyTime_uowhfCandidateInput
    {h : ℕ → List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun ⟨n, k, x⟩ => h n k x)
      (encKeyedInput encBits) encBits)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n κ M i j : γ → ℕ} {front msg : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hM : ComputableInPolyTime M encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hfront : ComputableInPolyTime front encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits) :
    ComputableInPolyTime
      (fun a => uowhfCandidateInput h (n a) (κ a) (M a) (i a) (j a) (front a) (msg a))
      encIn encBits := by
  polytime [uowhfCandidateInput]

/-! ### Deterministic tree collision witness -/

private theorem exists_step_eq_of_ne {α : Type*} (f g : ℕ → α) {n : ℕ}
    (h0 : f 0 ≠ g 0) (hn : f n = g n) :
    ∃ i < n, f i ≠ g i ∧ f (i + 1) = g (i + 1) := by
  induction n with
  | zero => exact absurd hn h0
  | succ m ih =>
    by_cases hm : f m = g m
    · obtain ⟨i, hi, hne, heq⟩ := ih hm
      exact ⟨i, by omega, hne, heq⟩
    · exact ⟨m, by omega, hm, hn⟩

private theorem listRows_succ_eq_snoc (r κ : ℕ) (K : List Bool) :
    BitString.listRows (r + 1) κ K = BitString.listRows r κ K ++ [BitString.listRow κ r K] := by
  simp only [BitString.listRows, List.range_succ, List.map_append, List.map_singleton]

private theorem uowhfCandidateInput_take_eq (h : ℕ → List Bool → List Bool → List Bool)
    {n κ M i j : ℕ} (hi : i ≤ n) (K msg : List Bool) :
    uowhfCandidateInput h n κ M i j (K.take (i * κ)) msg =
      uowhfCandidateInput h n κ M i j K msg := by
  unfold uowhfCandidateInput
  split_ifs with hlt
  · rw [BitString.listRows_take]
  · simp only [le_antisymm hi (Nat.not_lt.mp hlt), BitString.listRows_take]

/-- **Deterministic node-collision extraction for `uowhfTreeHash`**: whenever two distinct messages
`m₀ ≠ m₁` of length `< 2 ^ n` (with `m₀.length ≤ B`, `1 ≤ B`, and `n ≤ blockLen n`) produce
the same digest under `uowhfTreeHash`, there exist a subkey index `i ≤ n` and a pair index `j < B`
whose `2 * blockLen n`-bit candidate inputs collide under `BitString.listRow (keyLen n) i K`. -/
theorem exists_uowhfCandidateInput_collision
    {h : ℕ → List Bool → List Bool → List Bool} {keyLen blockLen : ℕ → ℕ}
    {n B : ℕ} {K m₀ m₁ : List Bool}
    (hM_ge : n ≤ blockLen n) (hB : 1 ≤ B)
    (hm₀_B : m₀.length ≤ B) (hm₀_pow : m₀.length < 2 ^ n) (hm₁_pow : m₁.length < 2 ^ n)
    (hlen_h : ∀ k x, k.length = keyLen n → x.length = 2 * blockLen n →
      (h n k x).length = blockLen n)
    (hne : m₀ ≠ m₁)
    (hcol : uowhfTreeHash h keyLen blockLen n K m₀ = uowhfTreeHash h keyLen blockLen n K m₁) :
    ∃ i ≤ n, ∃ j < B,
      let x₀ := uowhfCandidateInput h n (keyLen n) (blockLen n) i j K m₀
      let x₁ := uowhfCandidateInput h n (keyLen n) (blockLen n) i j K m₁
      x₀ ≠ x₁ ∧
        h n (BitString.listRow (keyLen n) i K) x₀ =
          h n (BitString.listRow (keyLen n) i K) x₁ := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    cases m₀ <;> cases m₁ <;> simp_all
  let κ := keyLen n
  let M := blockLen n
  have hM_pos : 1 ≤ M := hn.trans hM_ge
  let xFinal (m : List Bool) := uowhfCandidateInput h n κ M n 0 K m
  have hhash_final (m : List Bool) :
      uowhfTreeHash h keyLen blockLen n K m = h n (BitString.listRow κ n K) (xFinal m) := by
    simp only [uowhfTreeHash, xFinal, uowhfCandidateInput, lt_self_iff_false, ↓reduceIte, κ, M]
    refine padOrTake_eq_self (hlen_h _ _ (by simp) ?_)
    simp only [List.length_append, length_padOrTake, BitString.length_lowBits]
    omega
  by_cases hfinal_ne : xFinal m₀ ≠ xFinal m₁
  · exact ⟨n, le_rfl, 0, hB, hfinal_ne, (hhash_final m₀).symm.trans (hcol.trans (hhash_final m₁))⟩
  · push Not at hfinal_ne
    simp only [xFinal, uowhfCandidateInput, lt_self_iff_false, ↓reduceIte] at hfinal_ne
    obtain ⟨hroot_eq, hlow_eq⟩ := List.append_inj hfinal_ne (by simp only [length_padOrTake])
    have hpow_le : 2 ^ n ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM_ge
    have hlen_eq : m₀.length = m₁.length := by
      simpa only [BitString.lsbValue_lowBits (hm₀_pow.trans_le hpow_le),
        BitString.lsbValue_lowBits (hm₁_pow.trans_le hpow_le)] using
        congrArg BitString.lsbValue hlow_eq
    let L (m : List Bool) (r : ℕ) :=
      uowhfTreeLevels h n κ M (BitString.listRows r κ K) (uowhfLeaves M m)
    have hL0_ne : L m₀ 0 ≠ L m₁ 0 := fun heq =>
      hne (uowhfLeaves_injective_of_length_eq hM_pos hlen_eq
        (by simpa [L, BitString.listRows] using heq))
    have htop_eq {m : List Bool} (hm : m.length < 2 ^ n) :
        L m n = [padOrTake M ((L m n).headD [])] := by
      obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp
        (length_uowhfTreeLevels_eq_one h n κ M (BitString.listRows n κ K) (uowhfLeaves_ne_nil M m)
          (by rw [BitString.length_listRows, length_uowhfLeaves]
              exact max_le Nat.one_le_two_pow hm.le))
      have hw_len : w.length = M := forall_mem_uowhfTreeLevels (fun _ => length_padOrTake M _)
        (BitString.listRows n κ K) (fun _ => length_mem_uowhfLeaves) (hw ▸ List.mem_cons_self ..)
      dsimp only [L]
      rw [hw, List.headD_cons, padOrTake_eq_self hw_len]
    have hLn_eq : L m₀ n = L m₁ n := by
      rw [htop_eq hm₀_pow, htop_eq hm₁_pow]
      exact congrArg (· :: []) hroot_eq
    obtain ⟨i, hi_lt, hLi_ne, hLi_succ⟩ := exists_step_eq_of_ne (L m₀) (L m₁) hL0_ne hLn_eq
    have hstep_i (m : List Bool) :
        L m (i + 1) = uowhfTreeStep h n κ M (BitString.listRow κ i K) (L m i) := by
      simp [L, listRows_succ_eq_snoc, uowhfTreeLevels]
    rw [hstep_i m₀, hstep_i m₁] at hLi_succ
    have hLi_len_eq : (L m₀ i).length = (L m₁ i).length :=
      length_uowhfTreeLevels_eq_of_length_eq h n κ M _ (by simp only [length_uowhfLeaves, hlen_eq])
    have hLi_len_le_B : (L m₀ i).length ≤ B :=
      (length_uowhfTreeLevels_le h n κ M _ _).trans
        ((length_uowhfLeaves M m₀).le.trans (max_le hB hm₀_B))
    have hgt1 : ¬ (L m₀ i).length ≤ 1 := fun hle1 =>
      hLi_ne (by simpa [uowhfTreeStep, hle1, ← hLi_len_eq] using hLi_succ)
    have hmem (m : List Bool) : ∀ w ∈ L m i, w.length = M := fun _ =>
      forall_mem_uowhfTreeLevels (fun _ => length_padOrTake M _) _ fun _ => length_mem_uowhfLeaves
    obtain ⟨idx, hidx_lt, hidx_ne⟩ : ∃ idx : ℕ, ∃ h₀ : idx < (L m₀ i).length,
        (L m₀ i)[idx]'h₀ ≠ (L m₁ i)[idx]'(hLi_len_eq ▸ h₀) := by
      by_contra! hall
      exact hLi_ne (List.ext_getElem hLi_len_eq fun idx h₀ _ => hall idx h₀)
    let j := idx / 2
    have hj_half : j < ((L m₀ i).length + 1) / 2 := by omega
    refine ⟨i, hi_lt.le, j, by omega, ?_, ?_⟩
    · simp only [uowhfCandidateInput, uowhfPairInput, hi_lt, ↓reduceIte]
      intro hpair_eq
      obtain ⟨heven, hodd⟩ := List.append_inj hpair_eq (by simp only [length_padOrTake])
      have heq : padOrTake M ((L m₀ i).getD idx []) = padOrTake M ((L m₁ i).getD idx []) :=
        (show 2 * j = idx ∨ 2 * j + 1 = idx by omega).elim (· ▸ heven) (· ▸ hodd)
      simp only [List.getD_eq_getElem _ _ hidx_lt,
        List.getD_eq_getElem _ _ (hLi_len_eq ▸ hidx_lt),
        padOrTake_eq_self (hmem m₀ _ (List.getElem_mem hidx_lt)),
        padOrTake_eq_self (hmem m₁ _ (List.getElem_mem (hLi_len_eq ▸ hidx_lt)))] at heq
      exact hidx_ne heq
    · simp only [uowhfCandidateInput, hi_lt, ↓reduceIte]
      simp only [uowhfTreeStep, hgt1, ↓reduceIte, ← hLi_len_eq] at hLi_succ
      have hr₀ : j < (List.range (((L m₀ i).length + 1) / 2)).length :=
        List.length_range ▸ hj_half
      have hj_entry := congrArg (·[j]?) hLi_succ
      simp only [List.getElem?_map, List.getElem?_eq_getElem hr₀, List.getElem_range,
        Option.map_some, Option.some.injEq, padOrTake_eq_self (BitString.length_listRow κ i K)]
        at hj_entry
      rwa [padOrTake_eq_self (hlen_h _ _ (by simp [κ]) (by simp [M])),
        padOrTake_eq_self (hlen_h _ _ (by simp [κ]) (by simp [M]))] at hj_entry

/-! ### Two-stage planted-subkey reduction for `uowhfTreeHash` -/

/-- The state `uowhfTreeAdversary` saves between its two stages. -/
structure UowhfTreeState where
  /-- Whether the sampled dyadic slot encodes a node `(i, j)` with `i ≤ n`, `j < maxBlocks n`. -/
  active : Bool
  /-- The level `i` whose subkey is the challenge (`0` when inactive). -/
  level : ℕ
  /-- The block index `j` of the target node (`0` when inactive). -/
  block : ℕ
  /-- The `i` subkeys sampled before the challenge subkey. -/
  front : List Bool
  /-- The wrapped adversary's saved state. -/
  state : List Bool

/-- Framed declaration-order encoding of `UowhfTreeState` with unary `level` and `block`
(boolean `active`, unary `level` and `block`, bit-string `front` and `state`). -/
enc_structure encUowhfTreeState : UowhfTreeState where
  active : encBool, level : encUnary, block : encUnary, front : encBits, state : encBits

/-- The decoder of `encUowhfTreeState`. -/
@[expose]
def uowhfTreeStateDecoder : Decoder encUowhfTreeState :=
  (Decoder.bool.pair (Decoder.unary.pair (Decoder.unary.pair (Decoder.bits.pair Decoder.bits)))).map
    (fun (active, level, block, front, state) => ⟨active, level, block, front, state⟩)
    (fun s => (s.active, s.level, s.block, s.front, s.state))
    (fun _ => rfl) (fun (_, _, _, _, _) => rfl)

/-- Two-stage target-collision reduction from `uowhfTreeHash` to the underlying compression family
`h`: Stage 1 samples a dyadic slot `slot < (n + 1) * maxBlocks n` encoding `(i, j)` (`i ≤ n`,
`j < maxBlocks n`), runs `adversary.choose n`, samples `i` prefix subkeys `front` before seeing the
challenge subkey, and outputs the `(i, j)` target compression input `x₀`; Stage 2 receives the
challenge subkey `kStar`, samples the remaining `n - i` suffix subkeys `back`, runs
`adversary.find` on `front ++ kStar ++ back`, and extracts the `(i, j)` candidate input `x₁`. -/
@[expose]
noncomputable def uowhfTreeAdversary
    (h : ℕ → List Bool → List Bool → List Bool)
    (keyLen blockLen maxBlocks : ℕ → ℕ)
    (adversary : TargetCollisionFinder) : TargetCollisionFinder where
  choose n := do
    let slot ← sampleDyadicIndex ((n + 1) * maxBlocks n)
    let choice ← adversary.choose n
    let active := decide (slot < (n + 1) * maxBlocks n)
    let i := if active then slot / maxBlocks n else 0
    let j := if active then slot % maxBlocks n else 0
    let front ← BitString.sampleList (i * keyLen n)
    let x₀ := uowhfCandidateInput h n (keyLen n) (blockLen n) i j front choice.1
    return (x₀, encUowhfTreeState ⟨active, i, j, front, choice.2⟩)
  find n savedState kStar := do
    let s := uowhfTreeStateDecoder.decode savedState
    let i := min n s.level
    let back ← BitString.sampleList ((n - i) * keyLen n)
    let m₁ ← adversary.find n s.state (s.front ++ kStar ++ back)
    return if s.active then
      uowhfCandidateInput h n (keyLen n) (blockLen n) i s.block s.front m₁
    else []

/-- `uowhfTreeAdversary` is a uniform strict PPT `TargetCollisionFinder` whenever `h`, `keyLen`,
`blockLen`, `maxBlocks` are plain polynomial-time and `adversary` is strict PPT. -/
theorem isPPT_uowhfTreeAdversary
    {h : ℕ → List Bool → List Bool → List Bool}
    {keyLen blockLen maxBlocks : ℕ → ℕ} {adversary : TargetCollisionFinder}
    (hh : ComputableInPolyTime (fun ⟨n, k, x⟩ => h n k x)
      (encKeyedInput encBits) encBits)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hblockLen : ComputableInPolyTime blockLen encUnary encUnary)
    (hmaxBlocks : ComputableInPolyTime maxBlocks encUnary encUnary)
    (ha : adversary.IsPPT) :
    (uowhfTreeAdversary h keyLen blockLen maxBlocks adversary).IsPPT := by
  have ⟨hchoose, hfind⟩ := ha
  have := uowhfTreeStateDecoder.computableInPolyTime
  exact ⟨by ppt [uowhfTreeAdversary], by ppt [uowhfTreeAdversary]⟩

private theorem uniformList_bind_three_split {α : Type*} (a b c : ℕ)
    (Φ : List Bool → List Bool → List Bool → PMF α) :
    (BitString.uniformList a).bind (fun front =>
      (BitString.uniformList b).bind (fun mid =>
        (BitString.uniformList c).bind (fun back =>
          Φ front mid (front ++ mid ++ back)))) =
      (BitString.uniformList (a + b + c)).bind (fun K =>
        Φ (K.take a) ((K.drop a).take b) K) := by
  rw [Nat.add_assoc, BitString.uniformList_add a (b + c), BitString.uniformList_add b c]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun front hfront =>
    PMF.bind_congr_on_support _ _ _ fun mid hmid =>
      PMF.bind_congr_on_support _ _ _ fun back _ => ?_
  have hfront_len : front.length = a := BitString.length_of_mem_support_uniformList hfront
  have hmid_len : mid.length = b := BitString.length_of_mem_support_uniformList hmid
  simp only [List.append_assoc, List.take_left' hfront_len, List.drop_left' hfront_len,
    List.take_left' hmid_len]

private theorem listRow_eq_drop_take_of_le {κ n i : ℕ} (hi : i ≤ n) {K : List Bool}
    (hK : K.length = (n + 1) * κ) :
    (K.drop (i * κ)).take κ = BitString.listRow κ i K := by
  unfold BitString.listRow
  rw [List.take_append_of_le_length]
  rw [List.length_drop]
  exact Nat.le_sub_of_add_le (hK ▸ by nlinarith)

/-- **Concrete security bound for `uowhfTreeHash`**: at any security parameter `n` with
`n ≤ blockLen n`, `1 ≤ maxBlocks n`, and every supported message pair `(m₀, m₁)` of `adversary`
satisfying `m₀.length ≤ maxBlocks n`, `m₀.length < 2 ^ n`, and `m₁.length < 2 ^ n`, the
target-collision success probability of `adversary` against `uowhfTreeHash` is at most
`dyadicSize ((n + 1) * maxBlocks n)` times that of `uowhfTreeAdversary` against `h`. -/
theorem succProbability_targetCollisionGame_uowhfTreeHash_le
    {h : ℕ → List Bool → List Bool → List Bool}
    {keyLen blockLen maxBlocks : ℕ → ℕ}
    (adversary : TargetCollisionFinder) (n : ℕ)
    (hM_ge : n ≤ blockLen n) (hB : 1 ≤ maxBlocks n)
    (hlen_h : ∀ k x, k.length = keyLen n → x.length = 2 * blockLen n →
      (h n k x).length = blockLen n)
    (hm₀_bound : ∀ choice ∈ (ProbComp.eval (adversary.choose n)).support,
      choice.1.length ≤ maxBlocks n ∧ choice.1.length < 2 ^ n)
    (hm₁_bound : ∀ choice ∈ (ProbComp.eval (adversary.choose n)).support,
      ∀ K ∈ (BitString.uniformList ((n + 1) * keyLen n)).support,
      ∀ m₁ ∈ (ProbComp.eval (adversary.find n choice.2 K)).support,
      m₁.length < 2 ^ n) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * keyLen m)
          (uowhfTreeHash h keyLen blockLen) (fun _ _ => true) adversary n)) ≤
      (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval
            (targetCollisionGame keyLen h (fun m x => x.length == 2 * blockLen m)
              (uowhfTreeAdversary h keyLen blockLen maxBlocks adversary) n)) := by
  let κ := keyLen n; let M := blockLen n; let B := maxBlocks n; let bound := (n + 1) * B
  let validComp (m : ℕ) (x : List Bool) : Bool := x.length == 2 * blockLen m
  let μ : PMF ((List Bool × List Bool) × List Bool × List Bool) :=
    (ProbComp.eval (adversary.choose n)).bind fun choice =>
      (BitString.uniformList ((n + 1) * κ)).bind fun K =>
        (ProbComp.eval (adversary.find n choice.2 K)).map fun m₁ => (choice, K, m₁)
  let W (t : (List Bool × List Bool) × List Bool × List Bool) : Bool :=
    isCollision (uowhfTreeHash h keyLen blockLen n) (fun _ _ => true) n t.2.1 t.1.1 t.2.2
  let slotTrial (slot : ℕ) : Game :=
    let active := decide (slot < bound)
    let i := if active then slot / B else 0
    let j := if active then slot % B else 0
    (ProbComp.eval (adversary.choose n)).bind fun choice =>
      (BitString.uniformList (i * κ)).bind fun front =>
        (BitString.uniformList κ).bind fun kStar =>
          (BitString.uniformList ((n - min n i) * κ)).bind fun back =>
            (ProbComp.eval (adversary.find n choice.2 (front ++ kStar ++ back))).bind fun m₁ =>
              PMF.pure (isCollision (h n) validComp n kStar
                (uowhfCandidateInput h n κ M i j front choice.1)
                (if active then uowhfCandidateInput h n κ M (min n i) j front m₁ else []))
  have hred_eq :
      ProbComp.eval
        (targetCollisionGame keyLen h validComp
          (uowhfTreeAdversary h keyLen blockLen maxBlocks adversary) n) =
        (PMF.uniformOfFintype (Fin (dyadicSize bound))).bind (fun s => slotTrial s.val) := by
    dsimp only [targetCollisionGame, uowhfTreeAdversary, slotTrial, κ, M, B, bound]
    simp only [eval_sampleDyadicIndex, BitString.eval_sampleList, uowhfTreeStateDecoder.decode_enc,
      pmf_norm]
  have htree_eq :
      ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * keyLen m)
          (uowhfTreeHash h keyLen blockLen) (fun _ _ => true) adversary n) =
        μ.map W := by
    simp only [targetCollisionGame, μ, W, BitString.eval_sampleList, PMF.map, κ, pmf_norm]
  let Wi (slot : ℕ) (t : (List Bool × List Bool) × List Bool × List Bool) : Bool :=
    isCollision (h n) validComp n (BitString.listRow κ (slot / B) t.2.1)
      (uowhfCandidateInput h n κ M (slot / B) (slot % B) t.2.1 t.1.1)
      (uowhfCandidateInput h n κ M (slot / B) (slot % B) t.2.1 t.2.2)
  have hslot_eq (slot : ℕ) (hs : slot < bound) : slotTrial slot = μ.map (Wi slot) := by
    have hi_le : slot / B ≤ n := Nat.le_of_lt_succ
      (Nat.div_lt_of_lt_mul (by simpa only [B, bound, Nat.mul_comm] using hs))
    dsimp only [slotTrial, μ, Wi]
    simp only [hs, decide_true, ↓reduceIte, Nat.min_eq_right hi_le, PMF.map, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
    let Φ (front kStar full : List Bool) : PMF Bool :=
      (ProbComp.eval (adversary.find n choice.2 full)).bind fun m₁ =>
        PMF.pure (isCollision (h n) validComp n kStar
          (uowhfCandidateInput h n κ M (slot / B) (slot % B) front choice.1)
          (uowhfCandidateInput h n κ M (slot / B) (slot % B) front m₁))
    refine (uniformList_bind_three_split (slot / B * κ) κ ((n - slot / B) * κ) Φ).trans ?_
    rw [show slot / B * κ + κ + (n - slot / B) * κ = (n + 1) * κ by
      nlinarith [Nat.sub_add_cancel hi_le]]
    refine PMF.bind_congr_on_support _ _ _ fun K hK => ?_
    dsimp only [Φ]
    simp only [listRow_eq_drop_take_of_le hi_le (BitString.length_of_mem_support_uniformList hK),
      uowhfCandidateInput_take_eq h hi_le]
  have hsum_le : (μ.map W) true ≤ ∑ slot ∈ Finset.range bound, (slotTrial slot) true := by
    refine (PMF.map_true_le_sum μ (Finset.range bound) (F := Wi) fun t ht hW =>
      ?_).trans (Finset.sum_le_sum fun slot hslot =>
        (congrArg (· true) (hslot_eq slot (Finset.mem_range.mp hslot))).ge)
    supp_cases ht [μ] with ⟨choice, hchoice, K, hK, m₁, hm₁, rfl⟩
    obtain ⟨_, _, hne, hcol⟩ := isCollision_eq_true_iff.mp hW
    obtain ⟨hm₀_B, hm₀_pow⟩ := hm₀_bound choice hchoice
    obtain ⟨i, hi_le, j, hj_lt, hx_ne, hx_col⟩ :=
      exists_uowhfCandidateInput_collision hM_ge hB hm₀_B hm₀_pow
        (hm₁_bound choice hchoice K hK m₁ hm₁) hlen_h hne hcol
    have hslot_lt : i * B + j < bound := by nlinarith [show bound = (n + 1) * B from rfl]
    have hdiv : (i * B + j) / B = i := by
      rw [Nat.mul_comm i B, Nat.mul_add_div hB, Nat.div_eq_of_lt hj_lt, Nat.add_zero]
    have hmod : (i * B + j) % B = j := by
      rw [Nat.mul_comm i B, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
    exact ⟨i * B + j, Finset.mem_range.mpr hslot_lt, by
      simp only [Wi, hdiv, hmod, isCollision_eq_true_iff, validComp, beq_iff_eq,
        length_uowhfCandidateInput, true_and, M]
      exact ⟨hx_ne, hx_col⟩⟩
  have : NeZero (dyadicSize bound) := ⟨(dyadicSize_pos bound).ne'⟩
  have hbound_le : Game.succProbability (μ.map W) ≤
      ∑ slot ∈ Finset.range bound, Game.succProbability (slotTrial slot) := by
    ennreal_to_nnreal [Game.succProbability] using hsum_le
  rw [htree_eq, hred_eq]
  exact hbound_le.trans (Game.sum_succProbability_le_mul_uniform
    (Finset.range bound) (Finset.range_mono (lt_dyadicSize bound).le) slotTrial)

/-- Extend any `KeyedCompressionFamily` `C` (`2 * C.blockLen n → C.blockLen n` under
`C.keyLen n`-bit keys) to an unrestricted `KeyedHashFamily` on `List Bool` with
`(n + 1) * C.keyLen n`-bit keys and `C.blockLen n`-bit digests via `uowhfTreeHash`. Note that at
fixed `n`, `uowhfTreeHash` has injective tree capacity `< 2 ^ n` bits and discards extra roots
beyond `2 ^ n` via `List.headD`; asymptotic security on all `List Bool` relies on strict-PPT
adversary output-length bounds. -/
@[expose]
def KeyedCompressionFamily.treeHash (C : KeyedCompressionFamily) : KeyedHashFamily where
  keyLen := fun n => (n + 1) * C.keyLen n
  digestLen := C.blockLen
  eval := uowhfTreeHash C.eval C.keyLen C.blockLen
  keyLen_polyTime := by
    have := C.keyLen_polyTime
    fun_prop
  digestLen_polyTime := C.blockLen_polyTime
  polyTime := computableInPolyTime_uowhfTreeHash C.polyTime C.keyLen_polyTime C.blockLen_polyTime
  le_digestLen := C.le_blockLen
  length_eq := fun n K msg _ => length_uowhfTreeHash C.eval C.keyLen C.blockLen n K msg

/-- **Domain extension for target collision resistance** (adapting [NaorYung1989], 1995 revision,
Section 2.3 and [Goldreich2004], Section 6.4.3.2, June 2003 draft Constructions 6.4.24 and 6.4.26,
Propositions 6.4.25 and 6.4.27; cf. [BonehShoup2023], Section 8.11.3, pp. 339–340): if `C` is
target collision-resistant on `2 * C.blockLen n`-bit inputs, then `C.treeHash` is unrestrictedly
target collision-resistant on all `List Bool`. Strict-PPT admissibility bounds the output lengths of
both `adversary.choose` and `adversary.find` by polynomials in `n`, placing every supported `m₀` and
`m₁` strictly below `2 ^ n ≤ 2 ^ C.blockLen n` for all sufficiently large `n`. -/
theorem KeyedCompressionFamily.targetCollisionResistant_treeHash
    {C : KeyedCompressionFamily} (hC : C.TargetCollisionResistant) :
    C.treeHash.TargetCollisionResistant := by
  apply TargetCollisionResistantOn.of_negligible
  intro adversary hadversary
  obtain ⟨c₁, d₁, hlen₁⟩ := hadversary.choose.length_le
  obtain ⟨c₂, d₂, hlen₂⟩ := hadversary.find.length_le
  let maxBlocks (n : ℕ) : ℕ := c₁ * (n + 1) ^ d₁ + 1
  have hredPPT : (uowhfTreeAdversary C.eval C.keyLen C.blockLen maxBlocks adversary).IsPPT :=
    isPPT_uowhfTreeAdversary C.polyTime C.keyLen_polyTime C.blockLen_polyTime
      (by polytime [maxBlocks]) hadversary
  have hneg := hC.negligible _ hredPPT
  have hkeyLen_pb : PolynomiallyBounded C.keyLen := C.keyLen_polyTime.polynomiallyBounded
  have hmaxBlocks_pb : PolynomiallyBounded maxBlocks := by fun_prop
  have hfindCap_pb : PolynomiallyBounded
      (fun n => c₂ * (2 * n + 2 * maxBlocks n + (n + 1) * C.keyLen n + 4) ^ d₂) := by fun_prop
  have hbound : ∀ᶠ n in Filter.atTop,
      Game.succProbability (ProbComp.eval
        (targetCollisionGame C.treeHash.keyLen C.treeHash.eval (fun _ _ => true) adversary n)) ≤
      (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (targetCollisionGame C.keyLen C.eval C.validInput
            (uowhfTreeAdversary C.eval C.keyLen C.blockLen maxBlocks adversary) n)) := by
    filter_upwards [hmaxBlocks_pb.eventually_lt_two_pow,
        hfindCap_pb.eventually_lt_two_pow] with n hm₀_exp hm₁_exp
    have hchoice_le {choice} (hchoice : choice ∈ (ProbComp.eval (adversary.choose n)).support) :
        choice.1.length ≤ maxBlocks n ∧ choice.2.length ≤ maxBlocks n := by
      have henc := hlen₁ n choice hchoice
      enc_len [maxBlocks] at henc ⊢
    unfold KeyedCompressionFamily.treeHash KeyedCompressionFamily.validInput
    refine succProbability_targetCollisionGame_uowhfTreeHash_le
      adversary n (C.le_blockLen n) (Nat.le_add_left 1 _) (C.length_eq n)
      (fun choice hchoice => ⟨(hchoice_le hchoice).1, (hchoice_le hchoice).1.trans_lt hm₀_exp⟩)
      fun choice hchoice K hK m₁ hm₁ => ?_
    have hst_le := (hchoice_le hchoice).2
    have hK_len : K.length = (n + 1) * C.keyLen n := BitString.length_of_mem_support_uniformList hK
    have henc₂ := hlen₂ (n, choice.2, K) m₁ hm₁
    have hinput_le : (encProd encUnary (encProd encBits encBits) (n, choice.2, K)).length + 1 ≤
        2 * n + 2 * maxBlocks n + (n + 1) * C.keyLen n + 4 := by
      enc_len
    exact (henc₂.trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hinput_le d₂))).trans_lt hm₁_exp
  negligible eventually hbound

end Cslib.Crypto
