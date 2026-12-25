/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistantToOneWay
public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.Guessing.UniformList
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Implications and separations for second-preimage resistance

This module formalizes the hierarchy
$$\text{collision resistance} \implies
  \text{second-preimage resistance} \implies \text{one-wayness}$$
of [BonehShoup2023], Section 8.11.1, equation (8.17), p. 337, together with Exercise 8.23(b)–(d),
p. 353, and the two strict-separation constructions on bit strings:

* **Second-preimage resistance implies one-wayness under super-polynomial compression**
  ((8.17), second arrow, and Exercise 8.23(b) on bit strings): one-wayness is `OneWayOn` on the
  same domain `valid` as second-preimage resistance, both Definition 8.6.
  `inverterToSecondPreimage f adversary` feeds `f m` to an `Inverter`, with
  `isPPT_inverterToSecondPreimage`, the concrete bound
  `succProbability_inversionGameOn_le_secondPreimageGameOn_add`, and the asymptotic implication
  `SecondPreimageResistantOn.oneWayOn_of_outputLength` when `2 ^ outLen n / 2 ^ n` is
  negligible.
* **Collision resistance implies second-preimage resistance** ((8.17), first arrow, and
  Exercise 8.23(d)): the book states this for an unkeyed collision-resistant hash `H`; because
  `HashFamily H` is keyed with `(H key message).length = key.length`,
  `secondPreimageToCollisionFinder adversary r` turns a second-preimage finder for
  `CollisionResistantToOneWay.keyDigest H` at length `3 * n + r` into a `CollisionFinder` for `H`
  at parameter `n` (`isPPT_secondPreimageToCollisionFinder`), with exact zero-loss bound
  `succProbability_secondPreimageGame_keyDigest_le` and asymptotic implication
  `HashFamily.secondPreimageResistant_keyDigest`.
* **One-wayness does not imply second-preimage resistance** ([BonehShoup2023], Section 8.11.1,
  p. 337): `ignoreHeadBit f w = f w.tail` preserves `OneWayOn` (`OneWayOn.ignoreHeadBit`, via
  `ignoreHeadBitInverter` and `isPPT_ignoreHeadBitInverter`) while flipping the head bit
  (`flipHeadBit`) wins `secondPreimageGameOn` with probability `1`
  (`not_secondPreimageResistantOn_ignoreHeadBit`).
* **Second-preimage resistance does not imply one-wayness at polynomially bounded compression**
  ([BonehShoup2023], Exercise 8.23(c), p. 353, on bit strings): for a branch-width schedule
  `k : ℕ → ℕ`, `plantEasyBranchAt k H w` outputs `true :: w.drop (k w.length)` when the first
  `k w.length` bits of `w` are all `false` and `false :: H w` otherwise (with output lengths
  tracked by `length_plantEasyBranchAt` and `length_plantEasyBranchAt_eq`: for `k n ≥ 1` and
  `n ≥ k n`, compression ratio `s n = 2 ^ (k n - 1)`, which is strict compression `s n > 1` for
  `k n ≥ 2`, length-preserving at `k n = 1`, and 1-bit expanding at `k n = 0`). When `k` is unary
  polynomial-time computable, it preserves `SecondPreimageResistantOn` on any domain `valid` whose
  accepted answers at length `n` share branch width `k w'.length = k n` (such as Definition 8.6's
  fixed-length domain `fun n w => decide (w.length = n)`) via
  `SecondPreimageResistantOn.plantEasyBranchAt`. Conversely, for every `k : ℕ → ℕ` (with no
  computability assumption on `k`: any `OneWayOn` witness yields a unary polynomial-time schedule
  `kHat n = n + 1 - (plantEasyBranchAt k H (List.replicate n false)).length` agreeing with `k n`
  whenever `k n ≤ n`), `plantEasyBranchAt k H` fails `OneWayOn` whenever `(1 / 2) ^ k n` is
  non-negligible (in particular whenever `2 ^ k n` is polynomially bounded:
  `not_oneWayOn_plantEasyBranchAt` and `not_oneWayOn_plantEasyBranchAt_of_polynomiallyBounded`,
  via `plantEasyBranchAtInverter` and `isPPT_plantEasyBranchAtInverter`). Constant-`k`
  specialization `plantEasyBranch k H` follows as a corollary
  (`SecondPreimageResistantOn.plantEasyBranch`, `not_oneWayOn_plantEasyBranch`) and holds without
  length restrictions on `valid` (including `SecondPreimageResistant`).

## Main definitions

* `Cslib.Crypto.inverterToSecondPreimage`: wrap an `Inverter` into a `SecondPreimageFinder`.
* `Cslib.Crypto.secondPreimageToCollisionFinder`: reduction from
  `secondPreimageGame (keyDigest H)` to `collisionGame H`.
* `Cslib.Crypto.ignoreHeadBit`, `Cslib.Crypto.ignoreHeadBitInverter`:
  the Section 8.11.1 separation construction and its reductions (re-exporting
  `Cslib.Crypto.flipHeadBit` from `CslibFrontier.Crypto.Computational.FlipHeadBit`).
* `Cslib.Crypto.plantEasyBranchAt`, `Cslib.Crypto.plantEasyBranchAtInverter`: the schedule-indexed
  bit-string form of Exercise 8.23(c) and its inverter, with constant-`k` specializations
  `Cslib.Crypto.plantEasyBranch` and `Cslib.Crypto.plantEasyBranchInverter`.

## Main results

* `Cslib.Crypto.isPPT_inverterToSecondPreimage`,
  `Cslib.Crypto.succProbability_inversionGameOn_le_secondPreimageGameOn_add`,
  `Cslib.Crypto.SecondPreimageResistantOn.oneWayOn_of_outputLength`.
* `Cslib.Crypto.isPPT_secondPreimageToCollisionFinder`,
  `Cslib.Crypto.succProbability_secondPreimageGame_keyDigest_le`,
  `Cslib.Crypto.HashFamily.secondPreimageResistant_keyDigest`.
* `Cslib.Crypto.not_secondPreimageResistantOn_ignoreHeadBit`,
  `Cslib.Crypto.isPPT_ignoreHeadBitInverter`, `Cslib.Crypto.OneWayOn.ignoreHeadBit`.
* `Cslib.Crypto.length_plantEasyBranchAt`, `Cslib.Crypto.length_plantEasyBranchAt_eq`,
  `Cslib.Crypto.SecondPreimageResistantOn.plantEasyBranchAt`,
  `Cslib.Crypto.isPPT_plantEasyBranchAtInverter`,
  `Cslib.Crypto.le_succProbability_inversionOn_plantEasyBranchAt`,
  `Cslib.Crypto.not_oneWayOn_plantEasyBranchAt`,
  `Cslib.Crypto.not_oneWayOn_plantEasyBranchAt_of_polynomiallyBounded`, and their constant-`k`
  corollaries `Cslib.Crypto.length_plantEasyBranch`,
  `Cslib.Crypto.SecondPreimageResistantOn.plantEasyBranch`,
  `Cslib.Crypto.isPPT_plantEasyBranchInverter`,
  `Cslib.Crypto.le_succProbability_inversionOn_plantEasyBranch`,
  `Cslib.Crypto.not_oneWayOn_plantEasyBranch`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 8.11.1 (Definition 8.6, p. 336; equation (8.17), p. 337) and Exercise 8.23(b)–(d)
  (p. 353).
-/

public section

namespace Cslib.Crypto

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ## Second-preimage resistance implies one-wayness under super-polynomial compression -/

/-- Wrap an inverter `adversary` into a second-preimage finder by feeding it `f m`
([BonehShoup2023], Exercise 8.23(b), p. 353). -/
@[expose]
def inverterToSecondPreimage (f : List Bool → List Bool) (adversary : Inverter) :
    SecondPreimageFinder :=
  fun n m => adversary n (f m)

/-- Evaluating `f` and running a strict PPT inverter is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_inverterToSecondPreimage {f : List Bool → List Bool} {adversary : Inverter}
    (hf : ComputableInPolyTime f encBits encBits) (ha : IsPPT encBits adversary) :
    IsPPT encBits (inverterToSecondPreimage f adversary) := by
  realize_ppt [inverterToSecondPreimage]

/-- **Reduction from second-preimage search to inversion on a domain**: when `f` maps `n`-bit
inputs to `d`-bit digests, an inverter `adversary` at length `n` succeeds within `valid` with
probability at most `SPRadvOn[B, f] + 2 ^ d / 2 ^ n`, for the finder `B` that asks `adversary` to
invert `f m`. A winning answer `x'` is either a second preimage of the challenge `m`, which is a win
for `B` on the same domain, or `m` itself, which `adversary` guesses from `f m` with probability at
most `2 ^ d / 2 ^ n`. This is the factor-one form of [BonehShoup2023], Exercise 8.23(b), (8.22),
p. 353, whose generic form is `succProbability_inversionExperiment_uniform_le_add_card_div`. -/
theorem succProbability_inversionGameOn_le_secondPreimageGameOn_add
    {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool} {n d : ℕ}
    (hlen : ∀ w : List Bool, w.length = n → (f w).length = d) (adversary : Inverter) :
    Game.succProbability (ProbComp.eval (inversionGameOn f valid adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (secondPreimageGameOn f valid (inverterToSecondPreimage f adversary) n)) +
        (2 : ℝ≥0) ^ d / (2 : ℝ≥0) ^ n := by
  have hsplit :
      ProbComp.eval (inversionGameOn f valid adversary n) true ≤
        ProbComp.eval (secondPreimageGameOn f valid (inverterToSecondPreimage f adversary) n)
            true +
          ∑' m, BitString.uniformList n m * ProbComp.eval (adversary n (f m)) m := by
    simp only [inversionGameOn, secondPreimageGameOn, inverterToSecondPreimage, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList]
    change ((BitString.uniformList n).bind fun m =>
        (ProbComp.eval (adversary n (f m))).map fun x' => valid n x' && f x' == f m) true ≤
      ((BitString.uniformList n).bind fun m =>
        (ProbComp.eval (adversary n (f m))).map
          fun x' => valid n x' && (x' != m && f x' == f m)) true + _
    rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun m => ?_
    rw [← mul_add]
    gcongr
    refine (PMF.map_true_le_add _ (A := fun x' => valid n x' && (x' != m && f x' == f m))
      (B := fun x' => x' == m) fun x' _ h => ?_).trans ?_
    · by_cases hx : x' = m <;> simp_all
    · gcongr
      rw [PMF.map_apply_true, tsum_eq_single m (fun a ha => by simp [ha])]
      simp
  have hguess :
      ∑' m, BitString.uniformList n m * ProbComp.eval (adversary n (f m)) m ≤
        (((2 : ℝ≥0) ^ d / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) :=
    (PMF.tsum_uniformList_mul_apply_le f hlen (fun y => ProbComp.eval (adversary n y))).trans_eq
      (by rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_pow, ENNReal.coe_pow,
            ENNReal.coe_ofNat, one_div, div_eq_mul_inv])
  ennreal_to_nnreal [Game.succProbability] using hsplit.trans (add_le_add le_rfl hguess)

/-- **Equation (8.17), second implication, and Exercise 8.23(b)** ([BonehShoup2023], pp. 337, 353):
a function that is second-preimage resistant on `valid` (Definition 8.6, p. 336), whose `n`-bit
inputs have `outLen n`-bit digests for sufficiently large `n` with `2 ^ outLen n / 2 ^ n` negligible
(a super-polynomial compression factor `s(n) = 2 ^ n / 2 ^ outLen n`), is one-way on `valid`
(Definition 8.6). With `valid n w = decide (w.length = n)` both are Definition 8.6 on
`M = {0,1}ⁿ` and `T = {0,1}^(outLen n)`. -/
theorem SecondPreimageResistantOn.oneWayOn_of_outputLength
    {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (hf : SecondPreimageResistantOn f valid)
    (hlen : ∀ᶠ n in Filter.atTop, ∀ w : List Bool, w.length = n → (f w).length = outLen n)
    (hcomp : Negligible (fun n => (2 : ℝ≥0) ^ outLen n / (2 : ℝ≥0) ^ n)) :
    OneWayOn f valid := by
  refine OneWayOn.of_negligible hf.polyTime fun adversary hadversary => by
    have hspr := hf.negligible (inverterToSecondPreimage f adversary)
      (isPPT_inverterToSecondPreimage hf.polyTime hadversary)
    negligible eventually (hlen.mono fun _ hn =>
      succProbability_inversionGameOn_le_secondPreimageGameOn_add hn adversary)

/-! ## Collision resistance implies second-preimage resistance (Exercise 8.23(d) and (8.17)) -/

/-- Turn a second-preimage finder for `CollisionResistantToOneWay.keyDigest H` at input length
`3 * n + r` into a `CollisionFinder` for `H` at security parameter `n` by sampling a random
`(2 * n + r)`-bit message `x` and pairing `x` with the message part of the finder's answer. -/
@[expose]
noncomputable def secondPreimageToCollisionFinder (adversary : SecondPreimageFinder)
    (r : ℕ) : CollisionFinder := fun n key => do
  let message ← BitString.sampleList (2 * n + r)
  let candidate ← adversary (3 * n + r) (key ++ message)
  return (message, candidate.drop (candidate.length / 3))

/-- Sampling a `(2 * n + r)`-bit message, running `adversary (3 * n + r)`, and slicing the answer
is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_secondPreimageToCollisionFinder {adversary : SecondPreimageFinder}
    (hadversary : IsPPT encBits adversary) (r : ℕ) :
    IsPPT (encProd encBits encBits) (secondPreimageToCollisionFinder adversary r) :=
  CollisionResistantToOneWay.isPPT_finder (H := fun _ message => message) (by realize_ppt)
    hadversary r

/-- A second preimage `candidate ≠ key ++ message` of `key ++ message` under `keyDigest H` has the
same key `key` and a colliding message part `candidate.drop (candidate.length / 3) ≠ message`. -/
theorem isCollision_of_keyDigest_secondPreimage {H : List Bool → List Bool → List Bool}
    (hlen : ∀ key message, (H key message).length = key.length) (n : ℕ)
    {candidate key message : List Bool} {r : ℕ}
    (hmessage : message.length = 2 * key.length + r) (hr : r < 3)
    (hne : candidate ≠ key ++ message)
    (h : CollisionResistantToOneWay.keyDigest H candidate =
      CollisionResistantToOneWay.keyDigest H (key ++ message)) :
    isCollision H (fun _ _ => true) n key message
      (candidate.drop (candidate.length / 3)) = true := by
  rw [CollisionResistantToOneWay.keyDigest_append H hmessage hr] at h
  refine (CollisionResistantToOneWay.isCollision_or_eq_of_keyDigest_eq hlen n h).resolve_right
    fun heq => hne ?_
  simp only [CollisionResistantToOneWay.keyDigest] at h
  have hlength := congrArg List.length h
  simp only [List.length_append, hlen] at hlength
  calc
    candidate =
        candidate.take (candidate.length / 3) ++ candidate.drop (candidate.length / 3) :=
      (List.take_append_drop _ _).symm
    _ = key ++ message := by rw [(List.append_inj h (by omega)).1, heq]

/-- **Exercise 8.23(d), concrete bound for `keyDigest H`**: finding a second preimage of
`keyDigest H` at length `3 * n + r` with `r < 3` succeeds at most as often as
`secondPreimageToCollisionFinder adversary r` finds a collision for `H` at parameter `n`, with no
guessing loss. -/
theorem succProbability_secondPreimageGame_keyDigest_le
    {H : List Bool → List Bool → List Bool}
    (hlen : ∀ key message, (H key message).length = key.length)
    (adversary : SecondPreimageFinder) (n r : ℕ) (hr : r < 3) :
    Game.succProbability
      (ProbComp.eval
        (secondPreimageGame (CollisionResistantToOneWay.keyDigest H) adversary (3 * n + r))) ≤
      Game.succProbability
        (ProbComp.eval
          (collisionGame H (fun _ _ => true) (secondPreimageToCollisionFinder adversary r) n)) := by
  have h3 : 3 * n + r = n + (2 * n + r) := by omega
  have hsplit := h3 ▸ BitString.uniformList_add n (2 * n + r)
  apply Game.succProbability_mono
  simp only [secondPreimageGame, secondPreimageExperiment, collisionGame,
    secondPreimageToCollisionFinder, BitString.eval_sampleList, hsplit, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun key hkey =>
    PMF.bind_apply_mono_on_support _ _ fun message hmessage =>
      PMF.bind_apply_mono_on_support _ _ fun candidate _ => ?_
  cases hwin :
      ((candidate != key ++ message) &&
        (CollisionResistantToOneWay.keyDigest H candidate ==
          CollisionResistantToOneWay.keyDigest H (key ++ message)))
  · simp
  · rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hwin
    rw [isCollision_of_keyDigest_secondPreimage hlen n
      (by rw [BitString.length_of_mem_support_uniformList hmessage,
              BitString.length_of_mem_support_uniformList hkey]) hr hwin.1 hwin.2]

/-- **Equation (8.17), first implication, and Exercise 8.23(d)** ([BonehShoup2023], pp. 337, 353):
for a keyed collision-resistant hash family `H` with `(H key message).length = key.length`,
`CollisionResistantToOneWay.keyDigest H` replaces the book's unkeyed `H` and is second-preimage
resistant (and hence also `SecondPreimageResistantOn (keyDigest H) valid` for any `valid` via
`SecondPreimageResistantOn.mono`). -/
theorem HashFamily.secondPreimageResistant_keyDigest
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    SecondPreimageResistant (CollisionResistantToOneWay.keyDigest H) := by
  refine SecondPreimageResistantOn.of_negligible
    (CollisionResistantToOneWay.polyTime_keyDigest hH.polyTime)
    fun adversary hadversary => ?_
  have hcol (r : ℕ) := CollisionResistantOn.negligible hH.collisionResistant _
    (isPPT_secondPreimageToCollisionFinder hadversary r)
  have hε := (((hcol 0).add_fun (hcol 1)).add_fun (hcol 2)).div_const (by norm_num : 0 < 3)
  refine negligible_of_le hε fun N => ?_
  obtain ⟨n, r, hr, rfl⟩ : ∃ n r, r < 3 ∧ N = 3 * n + r :=
    ⟨N / 3, N % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod N 3).symm⟩
  have hdiv : (3 * n + r) / 3 = n := by omega
  rw [hdiv, ← secondPreimageGame_eq_secondPreimageGameOn]
  refine (succProbability_secondPreimageGame_keyDigest_le hH.length_eq adversary n r hr).trans ?_
  interval_cases r
  exacts [le_self_add.trans le_self_add, le_add_self.trans le_self_add, le_add_self]

/-! ## Separations: one-way does not imply second-preimage resistant, and Exercise 8.23(c) -/

/-- Drop the first bit before applying `f`: the bit-string form of `h'(m, b) := h(m)` from
[BonehShoup2023], Section 8.11.1, p. 337. -/
@[expose]
def ignoreHeadBit (f : List Bool → List Bool) (w : List Bool) : List Bool :=
  f w.tail

@[fun_prop]
theorem computableInPolyTime_ignoreHeadBit {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (ignoreHeadBit f) encBits encBits := by
  realize_ppt [ignoreHeadBit]

/-- **Section 8.11.1 separation, negative half** ([BonehShoup2023], p. 337) for
`SecondPreimageResistantOn`: for every `f` and every validity predicate `valid` admitting
`flipHeadBit` on sufficiently large `n`-bit inputs (including `fun n w => decide (w.length = n)`),
`ignoreHeadBit f` is not second-preimage resistant on `valid`. -/
theorem not_secondPreimageResistantOn_ignoreHeadBit (f : List Bool → List Bool)
    {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ x : List Bool, x.length = n →
      valid n (flipHeadBit x) = true) :
    ¬ SecondPreimageResistantOn (ignoreHeadBit f) valid := by
  refine not_secondPreimageResistantOn_of_le_succProbability one_ne_zero
    (fun _ w => pure (flipHeadBit w)) computableInPolyTime_flipHeadBit.isPPT ?_
  filter_upwards [hvalid] with n hvn
  rw [succProbability_secondPreimageGameOn_pure_eq_one
    fun x hx => ⟨hvn x hx, flipHeadBit_ne_self x, rfl⟩]

/-- Inverter for `f` at length `n` built from an inverter for `ignoreHeadBit f` at length `n + 1`:
run `adversary (n + 1)` and take the tail of its candidate preimage. -/
@[expose]
def ignoreHeadBitInverter (adversary : Inverter) : Inverter :=
  fun n y => List.tail <$> adversary (n + 1) y

@[program_certificate]
theorem isPPT_ignoreHeadBitInverter {adversary : Inverter} (ha : IsPPT encBits adversary) :
    IsPPT encBits (ignoreHeadBitInverter adversary) := by
  realize_ppt [ignoreHeadBitInverter]

/-- Inverting `ignoreHeadBit f` within `valid` at length `n + 1` succeeds at most as often as
`ignoreHeadBitInverter adversary` inverts `f` within `valid` at length `n`, when dropping the head
of a valid answer at length `n + 1` leaves a valid answer at length `n`. -/
theorem succProbability_inversionGameOn_ignoreHeadBit_succ_le (f : List Bool → List Bool)
    {valid : ℕ → List Bool → Bool} {n : ℕ}
    (hvalid : ∀ w, valid (n + 1) w = true → valid n w.tail = true) (adversary : Inverter) :
    Game.succProbability
        (ProbComp.eval (inversionGameOn (ignoreHeadBit f) valid adversary (n + 1))) ≤
      Game.succProbability
        (ProbComp.eval (inversionGameOn f valid (ignoreHeadBitInverter adversary) n)) := by
  apply Game.succProbability_mono
  simp only [inversionGameOn, ignoreHeadBit, ignoreHeadBitInverter, BitString.eval_sampleList,
    BitString.uniformList_succ, List.tail_cons, PMF.bind_const, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun x _ =>
    PMF.bind_apply_mono_on_support _ _ fun w _ => ?_
  cases hv : valid (n + 1) w <;> simp_all

/-- **Section 8.11.1 separation, positive half** ([BonehShoup2023], p. 337): if `f` is one-way on
`valid` (Definition 8.6, p. 336), then `ignoreHeadBit f`, the bit-string form of
`h'(m, b) := h(m)`, is one-way on `valid`, provided that for sufficiently large `n` dropping the
head of a valid answer at length `n + 1` leaves a valid answer at length `n`. With
`valid n w = decide (w.length = n)`, `ignoreHeadBit f` at length `n + 1` is `h'` on
`{0,1} × {0,1}ⁿ` for `h = f` on `{0,1}ⁿ`. It fails second-preimage resistance by
`not_secondPreimageResistantOn_ignoreHeadBit`. -/
theorem OneWayOn.ignoreHeadBit {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    (hf : OneWayOn f valid)
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ w, valid (n + 1) w = true → valid n w.tail = true) :
    OneWayOn (Cslib.Crypto.ignoreHeadBit f) valid := by
  refine OneWayOn.of_negligible (computableInPolyTime_ignoreHeadBit hf.polyTime)
    fun adversary hadversary => ?_
  have hinv := (hf.negligible (ignoreHeadBitInverter adversary)
    (isPPT_ignoreHeadBitInverter hadversary)).comp_of_polynomial_bound (bound := fun m => m + 1)
    (Filter.tendsto_sub_atTop_nat 1) (by fun_prop) (Filter.Eventually.of_forall fun _ => by omega)
  refine negligible_of_eventually_le hinv ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    (Filter.tendsto_sub_atTop_nat 1).eventually hvalid] with N hN hv
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using
    succProbability_inversionGameOn_ignoreHeadBit_succ_le f
      (by simpa only [Nat.add_sub_cancel] using hv) adversary

/-- The schedule-indexed bit-string form of Exercise 8.23(c) ([BonehShoup2023], p. 353): on a word
`w` of length `n = w.length`, when the first `k n` bits of `w` are all `false` (probability
`1 / 2 ^ k n` at length `n ≥ k n`, so `1 / (2 * s n)` with `2 * s n = 2 ^ k n`), output
`true :: w.drop (k n)`; otherwise output `false :: H w`. -/
@[expose]
def plantEasyBranchAt (k : ℕ → ℕ) (H : List Bool → List Bool) (w : List Bool) : List Bool :=
  if w.take (k w.length) == List.replicate (k w.length) false then
    true :: w.drop (k w.length)
  else
    false :: H w

/-- Evaluating `plantEasyBranchAt k H` is polynomial-time whenever `k` is unary polynomial-time
computable and `H` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_plantEasyBranchAt {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) {H : List Bool → List Bool}
    (hH : ComputableInPolyTime H encBits encBits) :
    ComputableInPolyTime (plantEasyBranchAt k H) encBits encBits := by
  realize_ppt [plantEasyBranchAt]

/-- Output length of `plantEasyBranchAt k H w`: when the first `k w.length` bits of `w` are `false`,
it has length `w.length - k w.length + 1`; otherwise `(H w).length + 1`. For `k n ≥ 1` and
`n ≥ k n`, if `H` maps `n`-bit inputs to `(n - k n)`-bit digests, then `plantEasyBranchAt k H` maps
`n`-bit inputs to `(n - k n + 1)`-bit digests (compression by `k n - 1` bits, ratio
`s n = 2 ^ (k n - 1)`, which is strict compression `s n > 1` when `k n ≥ 2` and length-preserving
when `k n = 1`); at `k n = 0` the `true` branch outputs `true :: w` of length `n + 1` (1-bit
expansion). -/
theorem length_plantEasyBranchAt (k : ℕ → ℕ) (H : List Bool → List Bool) (w : List Bool) :
    (plantEasyBranchAt k H w).length =
      if w.take (k w.length) == List.replicate (k w.length) false then
        w.length - k w.length + 1
      else
        (H w).length + 1 := by
  unfold plantEasyBranchAt
  split_ifs <;> simp

/-- When `H` maps an `n`-bit word `w` to an `(n - k n)`-bit digest, `plantEasyBranchAt k H w` has
length `n - k n + 1` on both branches. For `1 ≤ k n` and `k n ≤ n`, this equals `n - (k n - 1)`
(strict compression iff `2 ≤ k n`, length-preserving at `k n = 1`); at `k n = 0` it is `n + 1`
(1-bit expansion). -/
theorem length_plantEasyBranchAt_eq {k : ℕ → ℕ} {H : List Bool → List Bool} {n : ℕ}
    {w : List Bool} (hw : w.length = n) (hH : (H w).length = n - k n) :
    (plantEasyBranchAt k H w).length = n - k n + 1 := by
  rw [length_plantEasyBranchAt, hw, hH]
  split_ifs <;> rfl

/-- Any colliding input `w'` of `w` under `plantEasyBranchAt k H` with `k w'.length = k w.length`
also collides under `H`: among inputs with equal branch-prefix width, any word whose first
`k w.length` bits are `false` is uniquely determined by `plantEasyBranchAt k H w`. -/
theorem eq_of_plantEasyBranchAt_eq (k : ℕ → ℕ) (H : List Bool → List Bool)
    {w w' : List Bool} (hk : k w'.length = k w.length)
    (heq : plantEasyBranchAt k H w' = plantEasyBranchAt k H w) :
    H w' = H w := by
  unfold plantEasyBranchAt at heq
  rw [hk] at heq
  split_ifs at heq with hw' hw
  · refine congrArg H ?_
    rw [beq_iff_eq] at hw' hw
    calc
      w' = w'.take (k w.length) ++ w'.drop (k w.length) := (List.take_append_drop _ _).symm
      _ = w.take (k w.length) ++ w.drop (k w.length) := by rw [hw', hw, (List.cons.inj heq).2]
      _ = w := List.take_append_drop _ _
  · cases heq
  · cases heq
  · exact (List.cons.inj heq).2

/-- For every second-preimage finder `adversary` at length `n`, if every `valid n`-accepted word
`w'` has branch-prefix width `k w'.length = k n`, then `adversary`'s valid-domain success
probability against `plantEasyBranchAt k H` is at most its valid-domain success probability against
`H`. -/
theorem succProbability_secondPreimageGameOn_plantEasyBranchAt_le
    (k : ℕ → ℕ) (H : List Bool → List Bool) {valid : ℕ → List Bool → Bool} {n : ℕ}
    (hvalid : ∀ w' : List Bool, valid n w' = true → k w'.length = k n)
    (adversary : SecondPreimageFinder) :
    Game.succProbability
      (ProbComp.eval (secondPreimageGameOn (plantEasyBranchAt k H) valid adversary n)) ≤
      Game.succProbability (ProbComp.eval (secondPreimageGameOn H valid adversary n)) :=
  succProbability_secondPreimageGameOn_le_of_imp
    (fun _ x' hx hval _ heq =>
      ⟨hval, eq_of_plantEasyBranchAt_eq k H (hx ▸ hvalid x' hval) heq⟩)
    adversary

/-- **Exercise 8.23(c) on bit strings, schedule-indexed positive half** ([BonehShoup2023], p. 353):
if `H` is second-preimage resistant on `valid`, `k` is unary polynomial-time computable, and
eventually every `valid n`-accepted word `w'` satisfies `k w'.length = k n` (in particular for
Definition 8.6's fixed-length domain `valid n w = decide (w.length = n)`), then
`plantEasyBranchAt k H` is second-preimage resistant on `valid`. -/
theorem SecondPreimageResistantOn.plantEasyBranchAt {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) {H : List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} (hH : SecondPreimageResistantOn H valid)
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ w' : List Bool, valid n w' = true → k w'.length = k n) :
    SecondPreimageResistantOn (Cslib.Crypto.plantEasyBranchAt k H) valid := by
  refine SecondPreimageResistantOn.of_negligible
    (computableInPolyTime_plantEasyBranchAt hk hH.polyTime) fun adversary hadversary => ?_
  exact negligible_of_eventually_le (hH.negligible adversary hadversary)
    (hvalid.mono fun _ hn =>
      succProbability_secondPreimageGameOn_plantEasyBranchAt_le k H hn adversary)

/-- Inverter for `plantEasyBranchAt k H`: at parameter `n`, prepend `k n` `false` bits to the tail
of the digest. -/
@[expose]
def plantEasyBranchAtInverter (k : ℕ → ℕ) : Inverter :=
  fun n d => pure (List.replicate (k n) false ++ d.tail)

/-- Running `plantEasyBranchAtInverter k` is uniformly strict PPT whenever `k` is unary
polynomial-time computable. -/
@[program_certificate]
theorem isPPT_plantEasyBranchAtInverter {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) :
    IsPPT encBits (plantEasyBranchAtInverter k) := by
  realize_ppt [plantEasyBranchAtInverter]

/-- Quantitative inversion lower bound for `plantEasyBranchAtInverter k` on `plantEasyBranchAt k H`
([BonehShoup2023], Exercise 8.23(c), p. 353): for every `n ≥ k n` where `valid n` accepts all
`n`-bit words, `plantEasyBranchAtInverter k` succeeds with probability at least `(1 / 2) ^ k n`. -/
theorem le_succProbability_inversionOn_plantEasyBranchAt (k : ℕ → ℕ) (H : List Bool → List Bool)
    {valid : ℕ → List Bool → Bool} {n : ℕ} (hn : k n ≤ n)
    (hvalid : ∀ x : List Bool, x.length = n → valid n x = true) :
    ((1 / 2 : ℝ≥0) ^ k n : ℝ≥0) ≤
      Game.succProbability (ProbComp.eval
        (inversionGameOn (plantEasyBranchAt k H) valid (plantEasyBranchAtInverter k) n)) := by
  have hmass : (((1 / 2 : ℝ≥0) ^ k n : ℝ≥0) : ℝ≥0∞) ≤
      BitString.uniformList (k n) (List.replicate (k n) false) := by
    rw [ENNReal.coe_pow, one_div, ENNReal.coe_inv_two, ← ENNReal.inv_pow, ← one_div,
      ← PMF.map_id (BitString.uniformList (k n)), BitString.uniformList_map_apply]
    gcongr
    exact_mod_cast Finset.card_pos.mpr ⟨fun _ => false, by simp⟩
  have hsplit := (congrArg BitString.uniformList (Nat.add_sub_of_le hn).symm).trans
    (BitString.uniformList_add (k n) (n - k n))
  have henn : (((1 / 2 : ℝ≥0) ^ k n : ℝ≥0) : ℝ≥0∞) ≤
      ProbComp.eval
        (inversionGameOn (plantEasyBranchAt k H) valid (plantEasyBranchAtInverter k) n) true := by
    simp only [inversionGameOn, plantEasyBranchAtInverter, BitString.eval_sampleList, hsplit,
      pmf_norm]
    rw [PMF.bind_apply]
    refine (mul_one (((1 / 2 : ℝ≥0) ^ k n : ℝ≥0) : ℝ≥0∞)).symm.trans_le <|
      (mul_le_mul_of_nonneg_right hmass zero_le).trans <|
        (le_of_eq ?_).trans (le_tsum _ (List.replicate (k n) false))
    congr 1
    rw [PMF.bind_eq_pure_of_forall_mem_support (b := true) fun suf hsuf => by
      have hlen : (List.replicate (k n) false ++ suf).length = n := by
        rw [List.length_append, List.length_replicate,
          BitString.length_of_mem_support_uniformList hsuf, Nat.add_sub_of_le hn]
      simp [plantEasyBranchAt, hlen, hvalid _ hlen],
      PMF.pure_apply_self]
  ennreal_to_nnreal [Game.succProbability] using henn

/-- **Exercise 8.23(c) on bit strings, schedule-indexed negative half** ([BonehShoup2023], p. 353):
for every schedule `k : ℕ → ℕ` with `(1 / 2) ^ k n` non-negligible, `plantEasyBranchAt k H` is not
one-way (Definition 8.6, p. 336) on any domain `valid` containing the `n`-bit words for
sufficiently large `n`. No computability hypothesis on `k` is needed: any `OneWayOn` witness `hf`
exposes `kHat n = n + 1 - (plantEasyBranchAt k H (List.replicate n false)).length` in unary
polynomial time from `hf.polyTime`, agreeing with `k n` at every `n ≥ k n`, so
`plantEasyBranchAtInverter kHat` is strict PPT and inverts with probability at least
`(1 / 2) ^ k n` there, while lengths with `k n > n` satisfy `(1 / 2) ^ k n ≤ (1 / 2) ^ n`. -/
theorem not_oneWayOn_plantEasyBranchAt (k : ℕ → ℕ) (H : List Bool → List Bool)
    {valid : ℕ → List Bool → Bool}
    (hnonneg : ¬ Negligible (fun n => (1 / 2 : ℝ≥0) ^ k n))
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ x : List Bool, x.length = n → valid n x = true) :
    ¬ OneWayOn (plantEasyBranchAt k H) valid := by
  intro hf
  let kHat : ℕ → ℕ := fun n => n + 1 - (plantEasyBranchAt k H (List.replicate n false)).length
  have hkHat : ComputableInPolyTime kHat encUnary encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.length_bits_comp
        (hf.polyTime.comp (ComputableInPolyTime.bitsReplicate false)))
  have hneg :=
    hf.negligible (plantEasyBranchAtInverter kHat) (isPPT_plantEasyBranchAtInverter hkHat)
  refine hnonneg <| negligible_of_eventually_le
    (hneg.add (negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num)))
    (hvalid.mono fun n hn => ?_)
  by_cases hkn : k n ≤ n
  · have hEq : kHat n = k n := by
      have hlen : (plantEasyBranchAt k H (List.replicate n false)).length = n - k n + 1 := by
        simp only [length_plantEasyBranchAt, List.length_replicate, List.take_replicate,
          Nat.min_eq_left hkn, beq_self_eq_true, ↓reduceIte]
      dsimp only [kHat]
      omega
    have hinv :
        inversionGameOn (plantEasyBranchAt k H) valid (plantEasyBranchAtInverter k) n =
          inversionGameOn (plantEasyBranchAt k H) valid (plantEasyBranchAtInverter kHat) n := by
      simp only [inversionGameOn, plantEasyBranchAtInverter, hEq]
    exact (hinv ▸ le_succProbability_inversionOn_plantEasyBranchAt k H hkn hn).trans le_self_add
  · exact (pow_le_pow_of_le_one zero_le (by norm_num) (Nat.le_of_not_ge hkn)).trans le_add_self

/-- **Exercise 8.23(c) on bit strings for polynomially bounded power-of-two compression**
([BonehShoup2023], p. 353): for every schedule `k : ℕ → ℕ` with `2 ^ k n` polynomially bounded
(equivalently the compression ratio `s n = 2 ^ (k n - 1)` is polynomially bounded, with `k n ≥ 2`
for strict compression `s n > 1`), `plantEasyBranchAt k H` is not one-way on any domain containing
the `n`-bit words for sufficiently large `n` (with no computability hypothesis on `k`, as
`not_oneWayOn_plantEasyBranchAt` recovers `kHat` from `hf.polyTime`). -/
theorem not_oneWayOn_plantEasyBranchAt_of_polynomiallyBounded (k : ℕ → ℕ)
    (H : List Bool → List Bool) {valid : ℕ → List Bool → Bool}
    (hpoly : PolynomiallyBounded (fun n => 2 ^ k n))
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ x : List Bool, x.length = n → valid n x = true) :
    ¬ OneWayOn (plantEasyBranchAt k H) valid := by
  refine not_oneWayOn_plantEasyBranchAt k H ?_ hvalid
  have hnot := hpoly.not_negligible_inv
    (Filter.Eventually.of_forall fun n => Nat.two_pow_pos (k n)).frequently
  simpa only [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow] using hnot

/-- Constant-width specialization of `plantEasyBranchAt` ([BonehShoup2023], Exercise 8.23(c),
p. 353): when the first `k` bits of `w` are all `false` (probability `1 / 2 ^ k` at length `n ≥ k`,
so `1 / (2 * s)` with `2 * s = 2 ^ k`), output `true :: w.drop k`; otherwise output
`false :: H w`. -/
@[expose]
def plantEasyBranch (k : ℕ) (H : List Bool → List Bool) (w : List Bool) : List Bool :=
  plantEasyBranchAt (fun _ => k) H w

/-- Evaluating `plantEasyBranch k H` is polynomial-time whenever `H` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_plantEasyBranch (k : ℕ) {H : List Bool → List Bool}
    (hH : ComputableInPolyTime H encBits encBits) :
    ComputableInPolyTime (plantEasyBranch k H) encBits encBits :=
  computableInPolyTime_plantEasyBranchAt (ComputableInPolyTime.const k) hH

/-- Output length of `plantEasyBranch k H w`: when the first `k` bits of `w` are `false`, it has
length `w.length - k + 1`; otherwise `(H w).length + 1`. For `k ≥ 1` and `n ≥ k`, if `H` maps
`n`-bit inputs to `(n - k)`-bit digests, then `plantEasyBranch k H` maps `n`-bit inputs to
`(n - k + 1)`-bit digests (compressing by `k - 1` bits, so strict compression `s = 2 ^ (k - 1) > 1`
requires `k ≥ 2`, while `k = 1` is length-preserving); at `k = 0` the `true` branch outputs
`true :: w` of length `n + 1` (1-bit expansion). -/
theorem length_plantEasyBranch (k : ℕ) (H : List Bool → List Bool) (w : List Bool) :
    (plantEasyBranch k H w).length =
      if w.take k == List.replicate k false then w.length - k + 1 else (H w).length + 1 :=
  length_plantEasyBranchAt (fun _ => k) H w

/-- Every second preimage under `plantEasyBranch k H` is a second preimage under `H`: any word
whose first `k` bits are `false` is uniquely determined by `plantEasyBranch k H w`. -/
theorem eq_of_plantEasyBranch_eq (k : ℕ) (H : List Bool → List Bool)
    {w w' : List Bool} (_ : w' ≠ w)
    (heq : plantEasyBranch k H w' = plantEasyBranch k H w) :
    H w' = H w :=
  eq_of_plantEasyBranchAt_eq (fun _ => k) H rfl heq

/-- For every second-preimage finder `adversary`, its valid-domain success probability against
`plantEasyBranch k H` is at most its valid-domain success probability against `H`. -/
theorem succProbability_secondPreimageGameOn_plantEasyBranch_le
    (k : ℕ) (H : List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (adversary : SecondPreimageFinder) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval (secondPreimageGameOn (plantEasyBranch k H) valid adversary n)) ≤
      Game.succProbability (ProbComp.eval (secondPreimageGameOn H valid adversary n)) :=
  succProbability_secondPreimageGameOn_plantEasyBranchAt_le (fun _ => k) H (fun _ _ => rfl)
    adversary

/-- **Exercise 8.23(c) on bit strings, constant-`k` positive half** ([BonehShoup2023], p. 353):
if `H` is second-preimage resistant on `valid`, then `plantEasyBranch k H` is also second-preimage
resistant on `valid` (without length restrictions on `valid`, so in particular
`SecondPreimageResistant` when `H` is). -/
theorem SecondPreimageResistantOn.plantEasyBranch (k : ℕ) {H : List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} (hH : SecondPreimageResistantOn H valid) :
    SecondPreimageResistantOn (Cslib.Crypto.plantEasyBranch k H) valid :=
  hH.plantEasyBranchAt (ComputableInPolyTime.const k) (Filter.Eventually.of_forall fun _ _ _ => rfl)

/-- Inverter for `plantEasyBranch k H`: prepend `k` `false` bits to the tail of the digest. -/
@[expose]
def plantEasyBranchInverter (k : ℕ) : Inverter :=
  plantEasyBranchAtInverter (fun _ => k)

/-- Running `plantEasyBranchInverter k` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_plantEasyBranchInverter (k : ℕ) :
    IsPPT encBits (plantEasyBranchInverter k) :=
  isPPT_plantEasyBranchAtInverter (ComputableInPolyTime.const k)

/-- Quantitative inversion lower bound for `plantEasyBranchInverter k` on `plantEasyBranch k H`
([BonehShoup2023], Exercise 8.23(c), p. 353): for every `n ≥ k` where `valid n` accepts all
`n`-bit words, `plantEasyBranchInverter k` succeeds with probability at least `(1 / 2) ^ k`. -/
theorem le_succProbability_inversionOn_plantEasyBranch (k : ℕ) (H : List Bool → List Bool)
    {valid : ℕ → List Bool → Bool} {n : ℕ} (hn : k ≤ n)
    (hvalid : ∀ x : List Bool, x.length = n → valid n x = true) :
    ((1 / 2 : ℝ≥0) ^ k : ℝ≥0) ≤
      Game.succProbability (ProbComp.eval
        (inversionGameOn (plantEasyBranch k H) valid (plantEasyBranchInverter k) n)) :=
  le_succProbability_inversionOn_plantEasyBranchAt (fun _ => k) H hn hvalid

/-- **Exercise 8.23(c) on bit strings, constant-`k` negative half** ([BonehShoup2023], p. 353):
for every `k` and `H`, `plantEasyBranch k H` is not one-way (Definition 8.6, p. 336) on any domain
`valid` that contains the `n`-bit words for sufficiently large `n`: at length `n ≥ k`,
`plantEasyBranchInverter k` returns the sampled `n`-bit input with probability at least
`(1 / 2) ^ k`. -/
theorem not_oneWayOn_plantEasyBranch (k : ℕ) (H : List Bool → List Bool)
    {valid : ℕ → List Bool → Bool}
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ x : List Bool, x.length = n → valid n x = true) :
    ¬ OneWayOn (plantEasyBranch k H) valid :=
  not_oneWayOn_plantEasyBranchAt (fun _ => k) H
    (not_negligible_const (c := (1 / 2 : ℝ≥0) ^ k) (pow_ne_zero k (by norm_num))) hvalid

end Cslib.Crypto
