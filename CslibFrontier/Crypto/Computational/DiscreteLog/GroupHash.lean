/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Discrete-logarithm collision-resistant hash families

Over a `PrimeOrderGroupFamily`, this module formalizes the encoded collision-resistance reduction
for Katz and Lindell's discrete-logarithm hash ([KatzLindell2020], Section 9.4.2, Construction 9.78
and Theorem 9.79, pp. 357–359; [BonehShoup2023], Section 8.5.1). Given a group description
`d ← setup n`, fair-coin key generation `groupHashKeyGenProb` draws an approximately uniform
exponent `α ← F.sampleExp n d` and outputs `(d, F.smul (d, α, F.encode d (F.generator d)))`
(`groupHashSetupProb`, with `groupHashGenProb` composing an `IsPPTOn` group generator with
`groupHashKeyGenProb`). The ideal-sampling step `groupHashSetup` draws exact uniform
`α ← PMF.uniformOfFintype (ZMod (F.order d))` and outputs `(d, F.encode d (α • F.generator d))`.
Hashing a `2 * blockLen d`-bit input `x` splits `x` into two `blockLen d`-bit halves `(x₁, x₂)`
(read as natural numbers in little-endian binary via `ofBits`) and evaluates
`encode (x₁ • g + x₂ • h)` (`groupHash`).

When `2 ^ blockLen d ≤ F.order d`, the two `blockLen d`-bit halves represent elements strictly
below the prime order `q = F.order d`. Any collision `x ≠ y` of length `2 * blockLen d` with
`groupHash blockLen (d, encode d (α • g)) x = groupHash blockLen (d, encode d (α • g)) y` satisfies
`x₁ + x₂ * α = y₁ + y₂ * α` in `ZMod q` with `(y₂ : ZMod q) ≠ x₂`, so `extractNat`
recovers the discrete logarithm `α = (y₂ - x₂)⁻¹ * (x₁ - y₁)` in deterministic polynomial time.
This yields an exact zero-loss reduction on the ideal-sampling step
(`succProbability_collisionGameFor_groupHash_le_discreteLogGame`) and, via
`closeTo_groupHashSetupProb` (`1 / 2 ^ n` statistical closeness from `F.closeTo_uniform_sampleExp`),
a fair-coin reduction (`succProbability_collisionGameFor_groupHash_setupProb_le_discreteLogGame`)
and encoded collision resistance under `groupHashSetupProb`
(`DiscreteLog.collisionResistantForOn_groupHash_setupProb`).

This is the collision-resistance reduction of Theorem 9.79 for the encoded outputs. It does not
establish the packaging conditions discussed with Construction 9.78 ([KatzLindell2020],
pp. 357–358), which remain separate obligations for a client that needs a fixed-length compression
function:

* **Fixed digest width.** `PrimeOrderGroupFamily.encode` may produce variable-length or padded
  encodings, so no fixed output length is asserted; the source pads outputs to a fixed length.
* **Compression.** `2 ^ blockLen d ≤ F.order d` bounds only the input scalars. The source notes that
  the construction compresses only when group elements are represented in fewer bits than the
  input; no such representation-length bound is assumed here.
* **Efficient setup and ideal vs. fair-coin exponent sampling.** `groupHashSetup` draws an exact
  uniform exponent `α ← PMF.uniformOfFintype (ZMod (F.order d))`, which is not realized by a
  fair-coin `IsPPTOn` machine when `F.order d` is an odd prime; `groupHashSetup` and
  `succProbability_collisionGameFor_groupHash_le_discreteLogGame` are therefore the ideal-sampling
  intermediate step. Fair-coin exponent sampling is provided by `groupHashKeyGenProb`,
  `groupHashGenProb`, and `groupHashSetupProb`. In addition, `setup : ℕ → PMF F.Desc` is an
  arbitrary group-parameter distribution with no efficient-generation certificate; when a caller
  supplies an `IsPPTOn` group generator `gen`, `groupHashGenProb gen` is uniform strict PPT
  (`isPPTOn_groupHashGenProb`).

We also formalize the algebraic core of the multi-generator generalization ([KatzLindell2020],
Exercise 9.28, Construction 9.81, p. 363), `multiGeneratorHash d hs xs = ∑ i, xs i • hs i`, with
its linear homomorphisms and coordinate-wise discrete-logarithm extraction identity
(`multiGeneratorHash_extract_of_eq`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.groupHashSetup`: ideal-sampling public parameter distribution
  drawing `d ← setup n` and exact uniform `α ← ZMod (F.order d)` and returning
  `(d, F.encode d (α • F.generator d))`.
* `Cslib.Crypto.PrimeOrderGroupFamily.groupHashKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.groupHashGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.groupHashSetupProb`: fair-coin key generation using
  `F.sampleExp n d`, its composition with a group generator `gen`, and the resulting setup law.
* `Cslib.Crypto.PrimeOrderGroupFamily.validGroupHashInput`: domain predicate testing whether an
  input word has length `2 * blockLen pk.1`.
* `Cslib.Crypto.PrimeOrderGroupFamily.groupHash`: discrete-logarithm hash on
  `2 * blockLen pk.1`-bit inputs, splitting `x` at `blockLen pk.1` and evaluating
  `F.encodePedersenCommit` (encoded output; no fixed output width or compression is asserted).
* `Cslib.Crypto.PrimeOrderGroupFamily.groupHashToDLAdversary`: discrete-logarithm reduction from a
  `groupHash` collision finder via `extractNat`.
* `Cslib.Crypto.PrimeOrderGroupFamily.multiGeneratorHash`: multi-generator vector hash
  `∑ i, xs i • hs i` (algebraic core of [KatzLindell2020], Construction 9.81).

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.groupHash_encode`,
  `Cslib.Crypto.PrimeOrderGroupFamily.groupHash_append_of_length_eq`: algebraic characterization of
  `groupHash` via `pedersenCommit`.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_validGroupHashInput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_groupHash`: polynomial-time evaluation
  of the domain test and hash function when `blockLen` is polynomial-time in unary.
* `Cslib.Crypto.PrimeOrderGroupFamily.extractNat_eq_of_isCollisionFor_groupHash`: any valid
  `groupHash` collision under `h = α • g` when `2 ^ blockLen d ≤ F.order d` recovers `α`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_groupHashKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_groupHashGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.eval_groupHashKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.eval_groupHashGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_groupHashSetupProb`: uniform strict-PPT certificates,
  exact output laws, and `1 / 2 ^ n` statistical closeness between `groupHashSetup` and
  `groupHashSetupProb`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_groupHashToDLAdversary`,
  `.succProbability_collisionGameFor_groupHash_le_discreteLogGame`: uniform strict-PPT certificate
  for the discrete-logarithm reduction and ideal-sampling exact zero-loss reduction step under
  `groupHashSetup`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.collisionResistantForOn_groupHash_setupProb`,
  `.succProbability_collisionGameFor_groupHash_setupProb_le_discreteLogGame`: fair-coin concrete
  (`+ 1 / 2 ^ n`) and asymptotic encoded collision resistance under `groupHashSetupProb` (a step
  of [KatzLindell2020], Theorem 9.79, without the output-padding, compression, and efficient
  group-generator packaging obligations above).
* `Cslib.Crypto.PrimeOrderGroupFamily.multiGeneratorHash_add`,
  `Cslib.Crypto.PrimeOrderGroupFamily.multiGeneratorHash_smul`,
  `Cslib.Crypto.PrimeOrderGroupFamily.multiGeneratorHash_smul_generator_eq_iff`,
  `Cslib.Crypto.PrimeOrderGroupFamily.multiGeneratorHash_extract_of_eq`: algebraic laws and
  coordinate discrete-logarithm extraction for `multiGeneratorHash`
  (ingredients of the proof of [KatzLindell2020], Exercise 9.28(a); not proved here).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.4.2 (Construction 9.78 and Theorem 9.79, pp. 357–359) and Exercise 9.28
  (Construction 9.81, p. 363).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 8.5.1.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal BigOperators

variable (F : PrimeOrderGroupFamily)

/-! ### Discrete-logarithm hash family (Construction 9.78 & Theorem 9.79) -/

/-- Ideal-sampling setup distribution for the discrete-logarithm hash family (an intermediate step
toward [KatzLindell2020], Construction 9.78, p. 358): draw `d ← setup n` and an exact uniform
exponent `α ← PMF.uniformOfFintype (ZMod (F.order d))`, and output the public parameter
`(d, F.encode d (α • F.generator d))`. Because exact uniform sampling modulo an odd prime order is
not realized by a fair-coin `IsPPTOn` program, use `groupHashKeyGenProb` / `groupHashSetupProb`
for fair-coin key generation. -/
noncomputable def groupHashSetup (setup : ℕ → PMF F.Desc) (n : ℕ) :
    PMF (F.Desc × List Bool) := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  return (d, F.encode d (α • F.generator d))

/-- Fair-coin key generation for `groupHash` at group description `d`: draw an approximately uniform
exponent `α ← F.sampleExp n d` and output `(d, F.smul (d, α, F.encode d (F.generator d)))`. -/
noncomputable def groupHashKeyGenProb (n : ℕ) (d : F.Desc) : ProbComp (F.Desc × List Bool) := do
  let α ← F.sampleExp n d
  return (d, F.smul (d, α, F.encode d (F.generator d)))

/-- `groupHashKeyGenProb` is uniform strict PPT in `(1^n, d)` with output encoding
`encProd F.encDesc encBits`. -/
theorem isPPTOn_groupHashKeyGenProb :
    IsPPTOn (encProd encUnary F.encDesc) (encProd F.encDesc encBits)
      (fun p : ℕ × F.Desc => F.groupHashKeyGenProb p.1 p.2) := by
  realize_ppt [groupHashKeyGenProb]

/-- Composed fair-coin key generator for `groupHash`: run a group-parameter generator `gen n` and
then sample the public hash key with `F.groupHashKeyGenProb n d`. -/
noncomputable def groupHashGenProb (gen : ℕ → ProbComp F.Desc) (n : ℕ) :
    ProbComp (F.Desc × List Bool) := do
  let d ← gen n
  F.groupHashKeyGenProb n d

/-- Composing a uniform strict-PPT group generator `gen` with `F.groupHashKeyGenProb` yields a
uniform strict-PPT fair-coin key generator for `groupHash`. -/
theorem isPPTOn_groupHashGenProb {gen : ℕ → ProbComp F.Desc}
    (hgen : IsPPTOn encUnary F.encDesc gen) :
    IsPPTOn encUnary (encProd F.encDesc encBits) (F.groupHashGenProb gen) := by
  have _ := F.isPPTOn_groupHashKeyGenProb
  realize_ppt [groupHashGenProb]

/-- Fair-coin setup distribution for `groupHash`: draw `d ← setup n` and run
`F.groupHashKeyGenProb n d` using bounded fair-coin exponent sampling (`F.sampleExp`). -/
noncomputable def groupHashSetupProb (setup : ℕ → PMF F.Desc) (n : ℕ) :
    PMF (F.Desc × List Bool) := do
  let d ← setup n
  ProbComp.eval (F.groupHashKeyGenProb n d)

/-- The output law of `groupHashKeyGenProb n d` pushes forward the reduced `sampleExp` residue law
by `α ↦ (d, F.encode d (α • F.generator d))`. -/
theorem eval_groupHashKeyGenProb (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.groupHashKeyGenProb n d) =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        (fun α => (d, F.encode d (α • F.generator d))) := by
  simp only [groupHashKeyGenProb, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_comp,
    F.smul_encode]
  rfl

/-- Evaluating `F.groupHashGenProb gen n` yields
`F.groupHashSetupProb (fun k => ProbComp.eval (gen k)) n`. -/
theorem eval_groupHashGenProb (gen : ℕ → ProbComp F.Desc) (n : ℕ) :
    ProbComp.eval (F.groupHashGenProb gen n) =
      F.groupHashSetupProb (fun k => ProbComp.eval (gen k)) n := by
  simp only [groupHashGenProb, groupHashSetupProb, ProbComp.eval_bind, PMF.monad_bind_eq_bind]

open Classical in
/-- Replacing the exact-uniform exponent draw in `groupHashSetup` with bounded fair-coin sampling
`groupHashSetupProb` changes the public-parameter distribution by statistical distance at most
`1 / 2 ^ n`. -/
theorem closeTo_groupHashSetupProb (setup : ℕ → PMF F.Desc) (n : ℕ) :
    CloseTo (F.groupHashSetup setup n) (F.groupHashSetupProb setup n) (1 / 2 ^ n : ℝ≥0) := by
  dsimp only [groupHashSetup, groupHashSetupProb, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine CloseTo.bind_right (setup n) fun d _ => ?_
  rw [F.eval_groupHashKeyGenProb]
  exact (F.closeTo_uniform_sampleExp n d).map fun α => (d, F.encode d (α • F.generator d))

/-- Domain validity predicate for `groupHash`: at group parameter `pk = (d, h)`, valid inputs are
bit strings of length `2 * blockLen d`. -/
def validGroupHashInput (blockLen : F.Desc → ℕ) (_n : ℕ) (pk : F.Desc × List Bool)
    (x : List Bool) : Bool :=
  x.length == 2 * blockLen pk.1

@[simp]
theorem validGroupHashInput_eq_true_iff (blockLen : F.Desc → ℕ) (n : ℕ)
    (pk : F.Desc × List Bool) (x : List Bool) :
    F.validGroupHashInput blockLen n pk x = true ↔ x.length = 2 * blockLen pk.1 :=
  beq_iff_eq

/-- Discrete-logarithm hash function ([KatzLindell2020], Construction 9.78, p. 358), with the
source's fixed input length `2 * blockLen d` and an encoded group element as output: given public
parameter `pk = (d, h)` and input `x : List Bool`, split `x` at `w = blockLen d` into
`(x.take w, x.drop w)` and evaluate
`F.encodePedersenCommit (d, h, ofBits (x.take w), ofBits (x.drop w))`. -/
def groupHash (blockLen : F.Desc → ℕ) (pk : F.Desc × List Bool) (x : List Bool) : List Bool :=
  let w := blockLen pk.1
  F.encodePedersenCommit (pk.1, pk.2, ofBits (x.take w), ofBits (x.drop w))

/-- On an encoded group element `F.encode d h`, `groupHash` computes the encoding of
`F.pedersenCommit d h (ofBits (x.take (blockLen d))) (ofBits (x.drop (blockLen d)))`. -/
@[simp]
theorem groupHash_encode (blockLen : F.Desc → ℕ) (d : F.Desc) (h : F.Carrier d) (x : List Bool) :
    F.groupHash blockLen (d, F.encode d h) x =
      F.encode d (F.pedersenCommit d h
        (ofBits (x.take (blockLen d))) (ofBits (x.drop (blockLen d)))) := by
  simp [groupHash]

/-- When `x₁` has length `blockLen d`, hashing the concatenation `x₁ ++ x₂` under
`(d, F.encode d h)` evaluates `F.encode d (F.pedersenCommit d h (ofBits x₁) (ofBits x₂))`. -/
theorem groupHash_append_of_length_eq (blockLen : F.Desc → ℕ) (d : F.Desc) (h : F.Carrier d)
    {x₁ x₂ : List Bool} (hx₁ : x₁.length = blockLen d) :
    F.groupHash blockLen (d, F.encode d h) (x₁ ++ x₂) =
      F.encode d (F.pedersenCommit d h (ofBits x₁) (ofBits x₂)) := by
  rw [groupHash_encode, List.take_left' hx₁, List.drop_left' hx₁]

/-- Testing whether an input satisfies `validGroupHashInput blockLen` is computable in polynomial
time whenever `blockLen` is computable in polynomial time in unary. -/
theorem computableInPolyTime_validGroupHashInput {blockLen : F.Desc → ℕ}
    (hblock : ComputableInPolyTime blockLen F.encDesc encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × (F.Desc × List Bool) × List Bool =>
        F.validGroupHashInput blockLen p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encProd F.encDesc encBits) encBits)) encBool := by
  realize_ppt [validGroupHashInput]

/-- Evaluating `groupHash blockLen` is computable in polynomial time whenever `blockLen` is
computable in polynomial time in unary. -/
theorem computableInPolyTime_groupHash {blockLen : F.Desc → ℕ}
    (hblock : ComputableInPolyTime blockLen F.encDesc encUnary) :
    ComputableInPolyTime
      (fun p : (F.Desc × List Bool) × List Bool => F.groupHash blockLen p.1 p.2)
      (encProd (encProd F.encDesc encBits) encBits) encBits := by
  have _ := F.computableInPolyTime_encodePedersenCommit
  realize_ppt [groupHash]

/-- **Collision extraction for `groupHash`** (step 2 of the proof of [KatzLindell2020],
Theorem 9.79, pp. 358–359): if `2 ^ blockLen d ≤ F.order d`, any valid collision `(x, y)` for
`groupHash blockLen` under `(d, F.encode d (α • F.generator d))` recovers `α` with
`extractNat`. -/
theorem extractNat_eq_of_isCollisionFor_groupHash (blockLen : F.Desc → ℕ)
    (n : ℕ) (d : F.Desc) (α : ZMod (F.order d)) {x y : List Bool}
    (hsize : 2 ^ blockLen d ≤ F.order d)
    (hcoll : isCollisionFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
      (F.groupHash blockLen) (F.validGroupHashInput blockLen)
      n (d, F.encode d (α • F.generator d)) x y = true) :
    let w := blockLen d
    (extractNat (F.order d)
      (ofBits (y.drop w)) (ofBits (x.take w))
      (ofBits (x.drop w)) (ofBits (y.take w)) : ZMod (F.order d)) = α := by
  dsimp only
  set w := blockLen d
  rw [isCollisionFor_eq_true_iff, validGroupHashInput_eq_true_iff,
    validGroupHashInput_eq_true_iff, groupHash_encode, groupHash_encode] at hcoll
  rcases hcoll with ⟨hx_len, hy_len, hne, hhash⟩
  dsimp only at hx_len hy_len
  -- Two `w`-bit words that agree modulo the order are equal.
  have hcast {u v : List Bool} (hu : u.length = w) (hv : v.length = w)
      (h : (ofBits u : ZMod (F.order d)) = ofBits v) : u = v := by
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ((ofBits_lt_two_pow u).trans_le (hu ▸ hsize)),
      ZMod.val_natCast_of_lt ((ofBits_lt_two_pow v).trans_le (hv ▸ hsize))] at hval
    exact ofBits_injective_of_length_eq (hu.trans hv.symm) hval
  refine F.extractNat_eq_of_pedersenCommit_eq d α (fun h => hne ?_) (F.encode_injective d hhash)
  rw [← List.take_append_drop w x, ← List.take_append_drop w y,
    hcast (by rw [List.length_take, hx_len]; omega) (by rw [List.length_take, hy_len]; omega)
      (Prod.mk.inj h).1,
    hcast (by rw [List.length_drop, hx_len]; omega) (by rw [List.length_drop, hy_len]; omega)
      (Prod.mk.inj h).2]

/-- Turn a `groupHash` collision finder into a discrete-logarithm adversary by splitting the two
candidate colliding words at `blockLen d` and extracting `α` with `extractNat` in binary
([KatzLindell2020], Theorem 9.79, pp. 358–359). -/
def groupHashToDLAdversary (blockLen : F.Desc → ℕ)
    (adversary : CollisionFinderFor (F.Desc × List Bool))
    (n : ℕ) (pk : F.Desc × List Bool) : ProbComp (List Bool) := do
  let pair ← adversary n pk
  let w := blockLen pk.1
  return (extractNat (F.order pk.1)
    (ofBits (pair.2.drop w)) (ofBits (pair.1.take w))
    (ofBits (pair.1.drop w)) (ofBits (pair.2.take w))).bits

/-- **Ideal-sampling collision-to-discrete-logarithm reduction step** (a step of [KatzLindell2020],
Theorem 9.79, pp. 358–359): under the exact-uniform `F.groupHashSetup setup` law, whenever every
group `d` in the support of `setup n` satisfies `2 ^ blockLen d ≤ F.order d`, the collision-finding
success probability of `adversary` is at most the discrete-logarithm success probability of
`F.groupHashToDLAdversary blockLen adversary`. See
`succProbability_collisionGameFor_groupHash_setupProb_le_discreteLogGame` for the fair-coin
`groupHashSetupProb` transfer with `+ 1 / 2 ^ n` slack. -/
theorem succProbability_collisionGameFor_groupHash_le_discreteLogGame
    (setup : ℕ → PMF F.Desc) (blockLen : F.Desc → ℕ)
    (adversary : CollisionFinderFor (F.Desc × List Bool)) (n : ℕ)
    (hsize : ∀ d ∈ (setup n).support, 2 ^ blockLen d ≤ F.order d) :
    Game.succProbability
      (collisionGameFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
        (F.groupHashSetup setup) (F.groupHash blockLen) (F.validGroupHashInput blockLen)
        adversary n) ≤
      Game.succProbability
        (F.discreteLogGame setup (F.groupHashToDLAdversary blockLen adversary) n) := by
  dsimp only [collisionGameFor, Game.withSetup, collisionExperiment, groupHashSetup,
    discreteLogGame, groupHashToDLAdversary,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine Game.succProbability_bind_mono_on_support (setup n) fun d hd =>
    Game.succProbability_bind_mono_on_support _ fun α _ =>
      Game.succProbability_bind_mono_on_support _ fun pair _ => ?_
  by_cases hcoll : isCollisionFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
      (F.groupHash blockLen) (F.validGroupHashInput blockLen)
      n (d, F.encode d (α • F.generator d)) pair.1 pair.2 = true
  · simp [hcoll, F.extractNat_eq_of_isCollisionFor_groupHash blockLen n d α (hsize d hd) hcoll]
  · simp [Game.succProbability, Bool.eq_false_iff.mpr hcoll]

/-- `groupHashToDLAdversary` is uniform strict PPT whenever `blockLen` is computable in polynomial
time in unary and `adversary` is uniform strict PPT. -/
theorem isPPTOn_groupHashToDLAdversary {blockLen : F.Desc → ℕ}
    (hblock : ComputableInPolyTime blockLen F.encDesc encUnary)
    {adversary : CollisionFinderFor (F.Desc × List Bool)}
    (hA : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) (encProd encBits encBits)
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun p => F.groupHashToDLAdversary blockLen adversary p.1 p.2) := by
  realize_ppt [groupHashToDLAdversary]

/-- **Fair-coin collision-to-discrete-logarithm reduction** (a step of [KatzLindell2020],
Theorem 9.79, pp. 358–359): whenever every group `d` in the support of `setup n` satisfies
`2 ^ blockLen d ≤ F.order d`, the collision-finding success probability of `adversary` under the
fair-coin key distribution `F.groupHashSetupProb setup` is at most the discrete-logarithm success
probability of `F.groupHashToDLAdversary blockLen adversary` plus `1 / 2 ^ n`. -/
theorem succProbability_collisionGameFor_groupHash_setupProb_le_discreteLogGame
    (setup : ℕ → PMF F.Desc) (blockLen : F.Desc → ℕ)
    (adversary : CollisionFinderFor (F.Desc × List Bool)) (n : ℕ)
    (hsize : ∀ d ∈ (setup n).support, 2 ^ blockLen d ≤ F.order d) :
    Game.succProbability
      (collisionGameFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
        (F.groupHashSetupProb setup) (F.groupHash blockLen) (F.validGroupHashInput blockLen)
        adversary n) ≤
      Game.succProbability
        (F.discreteLogGame setup (F.groupHashToDLAdversary blockLen adversary) n) +
        1 / 2 ^ n := by
  have hadv : Game.advantage
      (collisionGameFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
        (F.groupHashSetupProb setup) (F.groupHash blockLen) (F.validGroupHashInput blockLen)
        adversary n)
      (collisionGameFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
        (F.groupHashSetup setup) (F.groupHash blockLen) (F.validGroupHashInput blockLen)
        adversary n) ≤ 1 / 2 ^ n := by
    dsimp only [collisionGameFor, Game.withSetup, PMF.monad_bind_eq_bind]
    exact Game.advantage_bind_le_of_closeTo (F.closeTo_groupHashSetupProb setup n).symm _
  exact (Game.succProbability_le_add_of_advantage_le hadv).trans
    (add_le_add
      (F.succProbability_collisionGameFor_groupHash_le_discreteLogGame
        setup blockLen adversary n hsize) le_rfl)

/-- **Fair-coin encoded collision resistance of `groupHash` under `DiscreteLog`** (encoded
collision-resistance reduction after [KatzLindell2020], Section 9.4.2, Theorem 9.79, pp. 358–359):
under `F.groupHashSetupProb setup` (fair-coin `F.sampleExp` exponent sampling via
`groupHashKeyGenProb`), if `F.DiscreteLog setup` holds, `blockLen` is computable in polynomial time
in unary, and `2 ^ blockLen d ≤ F.order d` for every `d ∈ (setup n).support` at all sufficiently
large `n`, then `F.groupHash blockLen` is collision-resistant on `F.validGroupHashInput blockLen`.
Fixed digest width, compression, and an efficient group-parameter generator `setup` remain separate
packaging obligations (when `setup` is realized by an `IsPPTOn` generator `gen`,
`F.groupHashGenProb gen` is uniform strict PPT by `isPPTOn_groupHashGenProb`). -/
theorem DiscreteLog.collisionResistantForOn_groupHash_setupProb {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {blockLen : F.Desc → ℕ} (hblock : ComputableInPolyTime blockLen F.encDesc encUnary)
    (hsize : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, 2 ^ blockLen d ≤ F.order d) :
    CollisionResistantForOn (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
      (encProd F.encDesc encBits) (F.groupHashSetupProb setup) (F.groupHash blockLen)
      (F.validGroupHashInput blockLen) := by
  refine CollisionResistantForOn.of_negligible fun adversary hA => negligible_of_eventually_le
    ((hDL _ (F.isPPTOn_groupHashToDLAdversary hblock hA)).add negligible_one_div_two_pow) ?_
  filter_upwards [hsize] with n hn
  exact F.succProbability_collisionGameFor_groupHash_setupProb_le_discreteLogGame
    setup blockLen adversary n hn

/-! ### Algebraic core of the multi-generator hash (Construction 9.81, Exercise 9.28) -/

/-- Algebraic multi-generator discrete-logarithm vector hash ([KatzLindell2020], Exercise 9.28,
Construction 9.81, p. 363; algebraic core only: `hs` is arbitrary, whereas KL's `Gen` fixes
`h₁ = g` and samples the other `hᵢ` uniformly, and no key generation or game is defined here):
given generators `hs : ι → F.Carrier d` and a scalar vector `xs : ι → ZMod (F.order d)`, compute
`∑ i, xs i • hs i`. -/
def multiGeneratorHash {ι : Type*} [Fintype ι] (d : F.Desc)
    (hs : ι → F.Carrier d) (xs : ι → ZMod (F.order d)) : F.Carrier d :=
  ∑ i, xs i • hs i

@[simp]
theorem multiGeneratorHash_zero {ι : Type*} [Fintype ι] (d : F.Desc)
    (hs : ι → F.Carrier d) :
    F.multiGeneratorHash d hs 0 = 0 := by
  simp [multiGeneratorHash]

/-- **Additive homomorphism of `multiGeneratorHash`**. -/
theorem multiGeneratorHash_add {ι : Type*} [Fintype ι] (d : F.Desc)
    (hs : ι → F.Carrier d) (xs ys : ι → ZMod (F.order d)) :
    F.multiGeneratorHash d hs (xs + ys) =
      F.multiGeneratorHash d hs xs + F.multiGeneratorHash d hs ys := by
  simp only [multiGeneratorHash, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- **Subtractive homomorphism of `multiGeneratorHash`**. -/
theorem multiGeneratorHash_sub {ι : Type*} [Fintype ι] (d : F.Desc)
    (hs : ι → F.Carrier d) (xs ys : ι → ZMod (F.order d)) :
    F.multiGeneratorHash d hs (xs - ys) =
      F.multiGeneratorHash d hs xs - F.multiGeneratorHash d hs ys := by
  simp only [multiGeneratorHash, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- **Scalar-multiplication homomorphism of `multiGeneratorHash`**. -/
theorem multiGeneratorHash_smul {ι : Type*} [Fintype ι] (d : F.Desc)
    (hs : ι → F.Carrier d) (c : ZMod (F.order d)) (xs : ι → ZMod (F.order d)) :
    F.multiGeneratorHash d hs (c • xs) = c • F.multiGeneratorHash d hs xs := by
  simp only [multiGeneratorHash, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- When `hs i = αs i • F.generator d` for each `i`, `multiGeneratorHash` evaluates
`(∑ i, xs i * αs i) • F.generator d`. -/
theorem multiGeneratorHash_smul_generator {ι : Type*} [Fintype ι] (d : F.Desc)
    (αs xs : ι → ZMod (F.order d)) :
    F.multiGeneratorHash d (fun i => αs i • F.generator d) xs =
      (∑ i, xs i * αs i) • F.generator d := by
  simp only [multiGeneratorHash, smul_smul, Finset.sum_smul]

/-- Two input vectors `xs, ys` collide under `hs i = αs i • F.generator d` if and only if
`∑ i, xs i * αs i = ∑ i, ys i * αs i` in `ZMod (F.order d)`. -/
theorem multiGeneratorHash_smul_generator_eq_iff {ι : Type*} [Fintype ι] (d : F.Desc)
    (αs xs ys : ι → ZMod (F.order d)) :
    F.multiGeneratorHash d (fun i => αs i • F.generator d) xs =
      F.multiGeneratorHash d (fun i => αs i • F.generator d) ys ↔
      ∑ i, xs i * αs i = ∑ i, ys i * αs i := by
  rw [multiGeneratorHash_smul_generator, multiGeneratorHash_smul_generator]
  exact (F.smul_generator_injective d).eq_iff

/-- **Coordinate discrete-logarithm extraction from a `multiGeneratorHash` collision**
(ingredient of the proof of [KatzLindell2020], Exercise 9.28(a), p. 363): if `xs` and `ys`
collide under `hs i = αs i • F.generator d` and differ at coordinate `j` (`ys j ≠ xs j`), then the
discrete logarithm `αs j` is given by
`(ys j - xs j)⁻¹ * ∑ i ∈ Finset.univ.erase j, (xs i - ys i) * αs i`. -/
theorem multiGeneratorHash_extract_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : F.Desc) (αs xs ys : ι → ZMod (F.order d)) {j : ι} (hj : ys j ≠ xs j)
    (hcoll : F.multiGeneratorHash d (fun i => αs i • F.generator d) xs =
      F.multiGeneratorHash d (fun i => αs i • F.generator d) ys) :
    αs j =
      (ys j - xs j)⁻¹ * ∑ i ∈ Finset.univ.erase j, (xs i - ys i) * αs i := by
  have hsplit : (xs j - ys j) * αs j + ∑ i ∈ Finset.univ.erase j, (xs i - ys i) * αs i = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun i => (xs i - ys i) * αs i) (Finset.mem_univ j)]
    simp only [sub_mul, Finset.sum_sub_distrib,
      (F.multiGeneratorHash_smul_generator_eq_iff d αs xs ys).mp hcoll, sub_self]
  rw [eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr hj)]
  linear_combination -hsplit

end Cslib.Crypto.PrimeOrderGroupFamily
