/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.GroupHash
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Sharp Small-Order Collision Attack on `groupHash`

Proves the exact necessity of the input half-block width bound `2 ^ blockLen d ≤ F.order d` for
`groupHash` under the ideal-sampling setup `F.groupHashSetup setup` (matching the bound in
`succProbability_collisionGameFor_groupHash_le_discreteLogGame` and
`DiscreteLog.collisionResistantForOn_groupHash_setupProb`; [KatzLindell2020], Section 9.4.2,
Construction 9.78 and Theorem 9.79, pp. 357–359).

Whenever a group description `d` satisfies `F.order d < 2 ^ blockLen d`, both `0` and `F.order d`
fit in `blockLen d` bits, so the two distinct `2 * blockLen d`-bit inputs `(0, 0)` and
`(F.order d, 0)` collide deterministically under `F.groupHash blockLen`. The explicit finder
`smallOrderCollider`:

1. achieves collision law `PMF.pure true` (`groupHashCollisionGame_smallOrderCollider_eq_pure_true`)
   and exact success probability `1` (`succProbability_groupHashCollisionGame_smallOrderCollider`)
   whenever `F.order d < 2 ^ blockLen d` on `(setup n₀).support`;
2. refutes `Game.SuccWithin (groupHashCollisionGame F setup blockLen) Within ε` at any `(n₀, r₀)`
   with `ε n₀ r₀ < 1` for every resource predicate `Within` admitting `smallOrderCollider F
   blockLen` (`not_groupHash_collision_succWithin_of_smallOrder`);
3. is uniform strict PPT whenever `blockLen` is computable in polynomial time in unary
   (`isPPTOn_smallOrderCollider`), refuting `CollisionResistantForOn` under `F.groupHashSetup`
   whenever `F.order d < 2 ^ blockLen d` holds on `(setup n).support` for infinitely many `n`
   (`not_collisionResistantForOn_groupHash_of_smallOrder`), matching the size threshold
   `2 ^ blockLen d ≤ F.order d` of `succProbability_collisionGameFor_groupHash_le_discreteLogGame`
   and `DiscreteLog.collisionResistantForOn_groupHash_setupProb`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.groupHashCollisionGame`: setup-parameterized `Game`
  measuring collision finding against `F.groupHash blockLen`.
* `Cslib.Crypto.PrimeOrderGroupFamily.smallOrderCollider`: deterministic collision finder
  outputting `(0, 0)` and `(F.order d, 0)` as `2 * blockLen d`-bit words.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.groupHashCollisionGame_smallOrderCollider_eq_pure_true`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_groupHashCollisionGame_smallOrderCollider`:
  exact probability-`1` collision law whenever `F.order d < 2 ^ blockLen d` across
  `(setup n₀).support`.
* `Cslib.Crypto.PrimeOrderGroupFamily.not_groupHash_collision_succWithin_of_smallOrder`: concrete
  `Game.SuccWithin` refutation at any `ε n₀ r₀ < 1` for every `Within` admitting
  `smallOrderCollider`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_smallOrderCollider`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_collisionResistantForOn_groupHash_of_smallOrder`:
  uniform strict-PPT certificate for `smallOrderCollider` and asymptotic refutation of
  `CollisionResistantForOn` when `F.order d < 2 ^ blockLen d` holds infinitely often.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.4.2, Construction 9.78 and Theorem 9.79, pp. 357–359.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Setup-parameterized `Game` for finding valid collisions in `F.groupHash blockLen`. -/
@[expose] noncomputable def groupHashCollisionGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (blockLen : F.Desc → ℕ)
    (adv : CollisionFinderFor (F.Desc × List Bool)) (n : ℕ) : Game :=
  collisionGameFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
    (F.groupHashSetup setup) (F.groupHash blockLen) (F.validGroupHashInput blockLen) adv n

/-- Deterministic collision finder for `F.groupHash blockLen` when `F.order d < 2 ^ blockLen d`:
outputs `(0, 0)` and `(F.order d, 0)` encoded as `2 * blockLen d`-bit words. -/
@[expose] def smallOrderCollider (F : PrimeOrderGroupFamily) (blockLen : F.Desc → ℕ) :
    CollisionFinderFor (F.Desc × List Bool) :=
  fun _ pk =>
    let w := blockLen pk.1
    pure (List.replicate (2 * w) false,
      Cslib.BitString.lowBits w (F.order pk.1) ++ List.replicate w false)

private theorem isCollisionFor_smallOrderCollider (F : PrimeOrderGroupFamily)
    (blockLen : F.Desc → ℕ) (n : ℕ) (d : F.Desc) (h : F.Carrier d)
    (hlt : F.order d < 2 ^ blockLen d) :
    isCollisionFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
      (F.groupHash blockLen) (F.validGroupHashInput blockLen) n (d, F.encode d h)
      (List.replicate (2 * blockLen d) false)
      (Cslib.BitString.lowBits (blockLen d) (F.order d) ++
        List.replicate (blockLen d) false) = true := by
  set w := blockLen d
  let x := List.replicate (2 * w) false
  let y := Cslib.BitString.lowBits w (F.order d) ++ List.replicate w false
  have hxlen : x.length = 2 * w := List.length_replicate
  have hlowlen : (Cslib.BitString.lowBits w (F.order d)).length = w :=
    Cslib.BitString.length_lowBits w (F.order d)
  have hylen : y.length = 2 * w := by
    simp only [y, List.length_append, hlowlen, List.length_replicate]
    omega
  have hx0_1 : ofBits (x.take w) = 0 := by
    simp only [x, List.take_replicate, Nat.min_eq_left (by omega : w ≤ 2 * w),
      ofBits_replicate_false]
  have hx0_2 : ofBits (x.drop w) = 0 := by
    simp only [x, List.drop_replicate, show 2 * w - w = w by omega, ofBits_replicate_false]
  have hy_1 : ofBits (y.take w) = F.order d := by
    simp only [y, List.take_left' hlowlen, ofBits_lowBits hlt]
  have hy_2 : ofBits (y.drop w) = 0 := by
    simp only [y, List.drop_left' hlowlen, ofBits_replicate_false]
  have hne : x ≠ y := by
    intro heq
    have h1 := congrArg (fun l => ofBits (l.take w)) heq
    rw [hx0_1, hy_1] at h1
    exact (F.prime_order d).ne_zero h1.symm
  have hhash : F.groupHash blockLen (d, F.encode d h) x =
      F.groupHash blockLen (d, F.encode d h) y := by
    rw [groupHash_encode, groupHash_encode, hx0_1, hx0_2, hy_1, hy_2]
    simp only [pedersenCommit, Nat.cast_zero, ZMod.natCast_self, zero_smul]
  rw [isCollisionFor_eq_true_iff, validGroupHashInput_eq_true_iff,
    validGroupHashInput_eq_true_iff]
  exact ⟨hxlen, hylen, hne, hhash⟩

/-- Whenever every group description `d ∈ (setup n₀).support` satisfies
`F.order d < 2 ^ blockLen d`, `smallOrderCollider` produces the point-mass winning distribution
`PMF.pure true`. -/
theorem groupHashCollisionGame_smallOrderCollider_eq_pure_true (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (blockLen : F.Desc → ℕ) (n₀ : ℕ)
    (hlt : ∀ d ∈ (setup n₀).support, F.order d < 2 ^ blockLen d) :
    groupHashCollisionGame F setup blockLen (smallOrderCollider F blockLen) n₀ =
      PMF.pure true := by
  dsimp only [groupHashCollisionGame, collisionGameFor, Game.withSetup, groupHashSetup,
    collisionExperiment, smallOrderCollider, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun d hd =>
    PMF.bind_eq_pure_of_forall_mem_support fun α _ => ?_
  rw [isCollisionFor_smallOrderCollider F blockLen n₀ d (α • F.generator d) (hlt d hd)]

/-- Exact probability-`1` collision success of `smallOrderCollider` whenever every supported group
description satisfies `F.order d < 2 ^ blockLen d`. -/
theorem succProbability_groupHashCollisionGame_smallOrderCollider (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (blockLen : F.Desc → ℕ) (n₀ : ℕ)
    (hlt : ∀ d ∈ (setup n₀).support, F.order d < 2 ^ blockLen d) :
    Game.succProbability
      (groupHashCollisionGame F setup blockLen (smallOrderCollider F blockLen) n₀) = 1 := by
  rw [groupHashCollisionGame_smallOrderCollider_eq_pure_true F setup blockLen n₀ hlt]
  simp [Game.succProbability]

/-- **Necessity of `2 ^ blockLen d ≤ F.order d` (concrete `Game.SuccWithin`)**: whenever every group
in `(setup n₀).support` satisfies `F.order d < 2 ^ blockLen d`, `smallOrderCollider` succeeds with
probability `1`, refuting `Game.SuccWithin (groupHashCollisionGame F setup blockLen) Within ε` at
any `(n₀, r₀)` with `ε n₀ r₀ < 1` for every resource predicate `Within` admitting
`smallOrderCollider F blockLen` (`hW`). -/
theorem not_groupHash_collision_succWithin_of_smallOrder (F : PrimeOrderGroupFamily)
    {Resource : Type*} (setup : ℕ → PMF F.Desc) (blockLen : F.Desc → ℕ)
    {Within : ℕ → Resource → CollisionFinderFor (F.Desc × List Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n₀ : ℕ) (r₀ : Resource)
    (hlt : ∀ d ∈ (setup n₀).support, F.order d < 2 ^ blockLen d)
    (hW : Within n₀ r₀ (smallOrderCollider F blockLen))
    (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (groupHashCollisionGame F setup blockLen) Within ε := by
  intro hsec
  have hle := hsec n₀ r₀ (smallOrderCollider F blockLen) hW
  rw [succProbability_groupHashCollisionGame_smallOrderCollider F setup blockLen n₀ hlt] at hle
  exact not_lt_of_ge hle hε

/-- `smallOrderCollider` is uniform strict PPT whenever `blockLen` is computable in polynomial time
in unary. -/
theorem isPPTOn_smallOrderCollider (F : PrimeOrderGroupFamily) {blockLen : F.Desc → ℕ}
    (hblock : ComputableInPolyTime blockLen F.encDesc encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) (encProd encBits encBits)
      (fun p => smallOrderCollider F blockLen p.1 p.2) := by
  realize_ppt [smallOrderCollider]

/-- **Sharp small-order asymptotic refutation for `groupHash` under `F.groupHashSetup`**: when
`blockLen` is computable in polynomial time in unary and `F.order d < 2 ^ blockLen d` holds on
`(setup n).support` for infinitely many `n`, `F.groupHash blockLen` is not collision-resistant
under `F.groupHashSetup setup` (showing necessity of the `2 ^ blockLen d ≤ F.order d` threshold
from `succProbability_collisionGameFor_groupHash_le_discreteLogGame`). -/
theorem not_collisionResistantForOn_groupHash_of_smallOrder (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {blockLen : F.Desc → ℕ}
    (hblock : ComputableInPolyTime blockLen F.encDesc encUnary)
    (hfreq : ∃ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, F.order d < 2 ^ blockLen d) :
    ¬ CollisionResistantForOn (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
      (encProd F.encDesc encBits) (F.groupHashSetup setup) (F.groupHash blockLen)
      (F.validGroupHashInput blockLen) := by
  intro hCR
  have hneg := hCR (smallOrderCollider F blockLen) (isPPTOn_smallOrderCollider F hblock)
  have htend : Filter.Tendsto
      (fun n => Game.succProbability
        (groupHashCollisionGame F setup blockLen (smallOrderCollider F blockLen) n))
      Filter.atTop (nhds 0) := by
    simpa [groupHashCollisionGame] using hneg 0
  have hev : ∀ᶠ n in Filter.atTop,
      Game.succProbability
        (groupHashCollisionGame F setup blockLen (smallOrderCollider F blockLen) n) < 1 :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨n, hlt, hlt1⟩ := (hfreq.and_eventually hev).exists
  rw [succProbability_groupHashCollisionGame_smallOrderCollider F setup blockLen n hlt] at hlt1
  exact lt_irrefl 1 hlt1

end Cslib.Crypto.PrimeOrderGroupFamily
