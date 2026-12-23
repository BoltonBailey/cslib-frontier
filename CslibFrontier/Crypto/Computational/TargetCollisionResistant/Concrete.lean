/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.EnhancedTargetCollisionResistant
public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.XorTarget
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security of target collision resistance, enhanced TCR, and tree UOWHF

Provides conditional resource-indexed (`Game.SuccWithin`) concrete transfer steps and sharp
finite-parameter counterexamples over
`CslibFrontier.Crypto.Computational.TargetCollisionResistant` and
`CslibFrontier.Crypto.Computational.EnhancedTargetCollisionResistant`.

## Cost models and scope

* **Conditional transfer steps (`..._of_reduction`, `#4088`, `#5285`):** Every `..._of_reduction`
  theorem in this module is a **conditional concrete transfer step**, not a self-contained concrete
  security reduction: each accepts a caller-supplied resource map `mapRes` and admissibility
  assumption (`hwithin` / `hTarget`) rather than deriving concrete machine runtimes and encoded
  program sizes. Asymptotic uniform strict-PPT certificates reside in the base modules. Subject to
  `#5285`, do not instantiate `Within` predicates with asymptotic `IsPPT` / `IsOraclePPT` or with
  unbounded-control predicates (such as `Game.WithinUnboundedControlTime` / `ComputesInTime`,
  which omit control-state count, work-tape count, and transition-table size and thus permit
  per-parameter lookup tables); computational instantiations must restrict encoded machine/circuit
  descriptions.
* **Negated refutations:** Rather than bundling per-attack negated wrappers, combine the exact
  success-probability equalities below with the generic `Game.SuccWithin.not_of_lt` lemma in
  `CslibFrontier/Crypto/Game/Concrete.lean`.
* **Shared helpers:** `tcrToCollisionFinder` and its exact game equality live in
  `CslibFrontier/Crypto/Computational/TargetCollisionResistant.lean`; `length_flipHeadBit_of_ne_nil`
  and `flipHeadBit_involutive` live in `CslibFrontier/Crypto/Computational/FlipHeadBit.lean`; the
  XOR-masked hash separating TCR from eTCR reuses `xorTargetHash id` from
  `CslibFrontier/Crypto/Computational/SecondPreimageResistant/XorTarget.lean`.

## Main definitions

* `Cslib.Crypto.TargetCollisionFinder.WithinMsgLen`: support-level input-length predicate for
  two-stage target-collision finders.
* `Cslib.Crypto.treeOverflowFinder`: explicit `2 ^ n + 1`-bit overflow finder breaking
  `uowhfTreeHash` beyond its `< 2 ^ n` capacity at every `n`.
* `Cslib.Crypto.fixedTreeOverflowFinder`: uniform strict-PPT constant-length overflow finder
  targeting an arbitrary fixed security parameter `n₀`.
* `Cslib.Crypto.targetedPairHash`: keyed hash with a single collapsing pair `{k, flipHeadBit k}`
  per key `k`, separating collision resistance from target collision resistance on `n`-bit inputs.
* `Cslib.Crypto.targetedPairCollisionFinder`: uniform strict-PPT collision finder breaking
  `targetedPairHash` in `collisionGame`.
* `Cslib.Crypto.flipPairEnhancedAdversary`: uniform strict-PPT adversary breaking `xorTargetHash id`
  in `enhancedTargetCollisionGame`.
* `Cslib.Crypto.appendTailKeyHash`: partial key-append construction `H n k msg ++ k.tail`
  dropping only the leading bit of `k`, sharpening Exercise 8.27(d) (`++ k`).
* `Cslib.Crypto.keyFlipEnhancedAdversary`: uniform strict-PPT two-stage enhanced target-collision
  adversary committing to target `m₀` and flipping the first bit of the sampled key via
  `flipHeadBit`.

## Main results

* `Cslib.Crypto.succWithin_targetCollisionGame_of_collision_of_reduction`: conditional CR-to-TCR
  concrete transfer step (`#4088`, `#5285`).
* `Cslib.Crypto.succWithin_targetCollisionGame_of_enhanced_of_reduction`: conditional eTCR-to-TCR
  concrete transfer step (`#4088`, `#5285`).
* `Cslib.Crypto.succWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction`: conditional
  TCR-to-eTCR concrete transfer step adapted from [BonehShoup2023], Exercise 8.27(d) (`#4088`,
  `#5285`).
* `Cslib.Crypto.isPPT_keyFlipEnhancedAdversary`,
  `Cslib.Crypto.succProbability_enhancedTargetCollisionGame_keyFlip_eq_one_of_eq`,
  `Cslib.Crypto.succWithin_targetCollisionGame_appendTailKeyHash`,
  `Cslib.Crypto.succProbability_enhancedTargetCollisionGame_appendTailKeyHash_eq_one`: Exercise
  8.27(d) sharpness showing that for key-independent injective `f`
  (`appendTailKeyHash (fun n _ m => f n m)`), omitting even 1 bit of `++ k` preserves exact
  `0`-error plain TCR while breaking eTCR with probability `1`.
* `Cslib.Crypto.succWithin_targetCollisionGame_uowhfTreeHash_of_reduction`: conditional
  domain-extension transfer step for `uowhfTreeHash` inside the `< 2 ^ n` capacity regime (`#4088`,
  `#5285`).
* `Cslib.Crypto.uowhfTreeHash_overflow_eq`,
  `Cslib.Crypto.succProbability_targetCollisionGame_uowhfTreeHash_overflow_eq_one`,
  `Cslib.Crypto.isPPT_fixedTreeOverflowFinder`,
  `Cslib.Crypto.succProbability_targetCollisionGame_uowhfTreeHash_fixedOverflow_eq_one`: sharp
  `> 2 ^ n` overflow collisions and probability-`1` attacks for every compression function `h`.
* `Cslib.Crypto.length_targetedPairHash`, `Cslib.Crypto.targetedPairHash_self_eq_flipHeadBit`,
  `Cslib.Crypto.succProbability_targetCollisionGame_targetedPairHash_le`,
  `Cslib.Crypto.succWithin_targetCollisionGame_targetedPairHash`,
  `Cslib.Crypto.isPPT_targetedPairCollisionFinder`,
  `Cslib.Crypto.succProbability_collisionGame_targetedPairHash_eq_one`: unconditional concrete CR
  vs. TCR separation on `n`-bit words.
* `Cslib.Crypto.succProbability_targetCollisionGame_xorTargetHash_id_eq_zero`,
  `Cslib.Crypto.succWithin_targetCollisionGame_xorTargetHash_id`,
  `Cslib.Crypto.isPPT_flipPairEnhancedAdversary`,
  `Cslib.Crypto.succProbability_enhancedTargetCollisionGame_xorTargetHash_id_eq_one`: unconditional
  concrete TCR vs. eTCR separation on `n`-bit words reusing `xorTargetHash id`.

## References

* [M. Naor, M. Yung, *Universal One-Way Hash Functions and their Cryptographic
  Applications*][NaorYung1989], Sections 2–3.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 8.11.2–8.11.3 and Exercise 8.27, p. 354.
-/

public section

namespace Cslib.Crypto

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Conditional concrete `Game.SuccWithin` transfers (`..._of_reduction`) -/

/-- **Conditional concrete transfer step (not a self-contained concrete reduction; `#4088`,
`#5285`)**: transfers a `Game.SuccWithin` bound on `collisionGame` to `targetCollisionGame` with
loss `1` and error `0`, assuming the caller-supplied resource map `mapRes` and admissibility premise
`hwithin` for `tcrToCollisionFinder A`. Computational callers must use `Within` predicates that
bound encoded machine descriptions rather than unbounded-control step predicates or asymptotic
`IsPPT`. -/
theorem succWithin_targetCollisionGame_of_collision_of_reduction
    {SourceResource TargetResource : Type*}
    {H : List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {SourceWithin : ℕ → SourceResource → CollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hCR : Game.SuccWithin (fun C n => ProbComp.eval (collisionGame H valid C n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (tcrToCollisionFinder A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame id (fun _ k msg => H k msg) valid A n))
      TargetWithin (fun n r => ε n (mapRes n r)) :=
  fun n r A hw => by
    simpa only [eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder] using
      hCR n (mapRes n r) (tcrToCollisionFinder A) (hwithin n r A hw)

/-- **Conditional concrete transfer step (not a self-contained concrete reduction; `#4088`,
`#5285`)**: transfers a `Game.SuccWithin` bound on `enhancedTargetCollisionGame` to
`targetCollisionGame` with loss `1` and error `0`, assuming the caller-supplied resource map
`mapRes` and admissibility premise `hwithin` for `A.toEnhancedFinder`. Computational callers must
use `Within` predicates that bound encoded machine descriptions rather than unbounded-control step
predicates or asymptotic `IsPPT`. -/
theorem succWithin_targetCollisionGame_of_enhanced_of_reduction
    {SourceResource TargetResource : Type*}
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    {SourceWithin : ℕ → SourceResource → EnhancedTargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hETCR : Game.SuccWithin
      (fun E n => ProbComp.eval (enhancedTargetCollisionGame keyLen H valid E n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) A.toEnhancedFinder) :
    Game.SuccWithin (fun A n => ProbComp.eval (targetCollisionGame keyLen H valid A n))
      TargetWithin (fun n r => ε n (mapRes n r)) :=
  fun n r A hw => by
    simpa only [← eval_enhancedTargetCollisionGame_toEnhancedFinder] using
      hETCR n (mapRes n r) A.toEnhancedFinder (hwithin n r A hw)

/-- **Conditional concrete transfer step (not the cited self-contained concrete security statement
of [BonehShoup2023], Exercise 8.27(d); `#4088`, `#5285`)**: transfers a `Game.SuccWithin` bound on
`targetCollisionGame` for `H` to `enhancedTargetCollisionGame` for `appendKeyHash H` with loss `1`
and error `0`, assuming the caller-supplied resource map `mapRes` and admissibility premise
`hwithin` for `E.toTargetFinder`. Computational callers must use `Within` predicates that bound
encoded machine descriptions rather than unbounded-control step predicates or asymptotic `IsPPT`. -/
theorem succWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction
    {SourceResource TargetResource : Type*}
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool}
    {SourceWithin : ℕ → SourceResource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → EnhancedTargetCollisionFinder → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hTCR : Game.SuccWithin
      (fun T n => ProbComp.eval (targetCollisionGame keyLen H valid T n)) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r E, TargetWithin n r E →
      SourceWithin n (mapRes n r) E.toTargetFinder) :
    Game.SuccWithin
      (fun E n => ProbComp.eval (enhancedTargetCollisionGame keyLen (appendKeyHash H) valid E n))
      TargetWithin (fun n r => ε n (mapRes n r)) :=
  fun n r E hw =>
    (succProbability_enhancedTargetCollisionGame_appendKeyHash_le keyLen H valid E n).trans
      (hTCR n (mapRes n r) E.toTargetFinder (hwithin n r E hw))

/-! ### Exercise 8.27(d) sharpness: omitting the leading key bit (`appendTailKeyHash`) -/

/-- Partial key-append construction `H n k msg ++ k.tail` that omits only the leading bit of `k`,
sharpening [BonehShoup2023], Exercise 8.27(d)'s full `appendKeyHash` (`H n k msg ++ k`). -/
@[expose]
def appendTailKeyHash (H : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (k msg : List Bool) : List Bool :=
  H n k msg ++ k.tail

/-- Explicit two-stage strict-PPT enhanced target-collision adversary targeting fixed message `m₀`:
Stage 1 outputs `(m₀, [])`, and Stage 2 flips the first bit of the challenged key via `flipHeadBit`,
returning `(flipHeadBit k, m₀)`. -/
def keyFlipEnhancedAdversary (m₀ : List Bool) : EnhancedTargetCollisionFinder where
  choose _ := pure (m₀, [])
  find _ _ key := pure (flipHeadBit key, m₀)

/-- For every fixed `m₀ : List Bool`, `keyFlipEnhancedAdversary m₀` is uniformly strict PPT in both
stages. -/
theorem isPPT_keyFlipEnhancedAdversary (m₀ : List Bool) :
    (keyFlipEnhancedAdversary m₀).IsPPT where
  choose := by realize_ppt [keyFlipEnhancedAdversary]
  find := by realize_ppt [keyFlipEnhancedAdversary]

private theorem succProbability_enhancedTargetCollisionGame_pure_eq_one
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {n : ℕ} {m₀ : List Bool} {f : List Bool → List Bool × List Bool}
    {A : EnhancedTargetCollisionFinder}
    (hchoose : A.choose n = pure (m₀, [])) (hfind : ∀ k, A.find n [] k = pure (f k))
    (hwin : ∀ k, k.length = keyLen n →
      valid n m₀ = true ∧ valid n (f k).2 = true ∧ (f k).1.length = keyLen n ∧
        f k ≠ (k, m₀) ∧ H n (f k).1 (f k).2 = H n k m₀) :
    Game.succProbability (ProbComp.eval (enhancedTargetCollisionGame keyLen H valid A n)) = 1 := by
  simp only [enhancedTargetCollisionGame, hchoose, hfind, ProbComp.eval_bind, ProbComp.eval_pure,
    pure_bind, BitString.eval_sampleList]
  exact Game.succProbability_bind_eq_of_support _ fun k hk =>
    Game.succProbability_eq_one_iff.mpr <| congrArg PMF.pure <|
      isEnhancedTargetCollision_eq_true_iff.mpr <|
        hwin k (BitString.length_of_mem_support_uniformList hk)

/-- **Exact probability-`1` enhanced target-collision break via `keyFlipEnhancedAdversary`**: at any
`n` with `1 ≤ keyLen n`, valid `m₀`, and invariance `H n (flipHeadBit k) m₀ = H n k m₀`,
`keyFlipEnhancedAdversary m₀` wins `enhancedTargetCollisionGame` with probability `1`. -/
theorem succProbability_enhancedTargetCollisionGame_keyFlip_eq_one_of_eq
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {n : ℕ} {m₀ : List Bool}
    (hkey : 1 ≤ keyLen n) (hm₀ : valid n m₀ = true)
    (heq : ∀ k, k.length = keyLen n → H n (flipHeadBit k) m₀ = H n k m₀) :
    Game.succProbability
      (ProbComp.eval
        (enhancedTargetCollisionGame keyLen H valid (keyFlipEnhancedAdversary m₀) n)) = 1 :=
  succProbability_enhancedTargetCollisionGame_pure_eq_one rfl (fun _ => rfl) fun k hk =>
    ⟨hm₀, hm₀, (length_flipHeadBit_of_ne_nil (List.ne_nil_of_length_pos (hk ▸ hkey))).trans hk,
      fun h => flipHeadBit_ne_self k (Prod.mk.inj h).1, heq k hk⟩

private theorem succProbability_targetCollisionGame_eq_zero_of_inj
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} (adversary : TargetCollisionFinder) (n : ℕ)
    (hinj : ∀ k m₀ m₁, valid n m₀ = true → valid n m₁ = true → H n k m₀ = H n k m₁ → m₀ = m₁) :
    Game.succProbability (ProbComp.eval (targetCollisionGame keyLen H valid adversary n)) = 0 :=
  Game.succProbability_eq_zero_iff.mpr <| by
    have hno (k m₀ m₁ : List Bool) : isCollision (H n) valid n k m₀ m₁ = false :=
      Bool.eq_false_iff.mpr fun h =>
        let ⟨hm₀, hm₁, hne, heq⟩ := isCollision_eq_true_iff.mp h
        hne (hinj k m₀ m₁ hm₀ hm₁ heq)
    simp only [targetCollisionGame, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, hno, PMF.bind_const]

/-- **Exact `0`-error plain TCR for `appendTailKeyHash (fun n _ m => f n m)`**: fixing `k` fixes
`k.tail`, so `m ↦ f n m ++ k.tail` inherits injectivity on `valid n` (covering unrestricted
`List Bool` via `f := fun _ m => m`). -/
theorem succWithin_targetCollisionGame_appendTailKeyHash
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop)
    (keyLen : ℕ → ℕ) (f : ℕ → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (hinj : ∀ n m₀ m₁, valid n m₀ = true → valid n m₁ = true → f n m₀ = f n m₁ → m₀ = m₁) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame keyLen (appendTailKeyHash (fun n _ m => f n m)) valid A n))
      Within (fun _ _ => 0) :=
  fun n _ A _ => (succProbability_targetCollisionGame_eq_zero_of_inj A n fun _ m₀ m₁ hm₀ hm₁ heq =>
    hinj n m₀ m₁ hm₀ hm₁ (List.append_cancel_right heq)).le

/-- **Omitting even 1 bit of `++ k` (`appendTailKeyHash`) breaks eTCR with probability `1`**: since
`(flipHeadBit k).tail = k.tail`, `keyFlipEnhancedAdversary m₀` wins with probability `1` whenever
`1 ≤ keyLen n` and `valid n m₀ = true`. Combine with `Game.SuccWithin.not_of_lt` to refute any
admitting `(Within, ε)` with `ε n r < 1`. -/
theorem succProbability_enhancedTargetCollisionGame_appendTailKeyHash_eq_one
    {keyLen : ℕ → ℕ} {f : ℕ → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {n : ℕ} {m₀ : List Bool} (hkey : 1 ≤ keyLen n) (hm₀ : valid n m₀ = true) :
    Game.succProbability
      (ProbComp.eval
        (enhancedTargetCollisionGame keyLen (appendTailKeyHash (fun n _ m => f n m)) valid
          (keyFlipEnhancedAdversary m₀) n)) = 1 :=
  succProbability_enhancedTargetCollisionGame_keyFlip_eq_one_of_eq hkey hm₀ fun _ _ => rfl

/-! ### Domain-extended tree UOWHF (`uowhfTreeHash`): concrete transfer and capacity boundary -/

/-- Concrete output-length predicate for `TargetCollisionFinder` at security parameter `n`:
every supported stage-1 target `choice.1` has length at most `bound.1`, and every supported stage-2
response `m₁` against `keyLen n`-bit keys has length at most `bound.2`. -/
@[expose]
def TargetCollisionFinder.WithinMsgLen (keyLen : ℕ → ℕ)
    (n : ℕ) (bound : ℕ × ℕ) (adversary : TargetCollisionFinder) : Prop :=
  (∀ choice ∈ (ProbComp.eval (adversary.choose n)).support, choice.1.length ≤ bound.1) ∧
  (∀ choice ∈ (ProbComp.eval (adversary.choose n)).support,
    ∀ K ∈ (BitString.uniformList (keyLen n)).support,
    ∀ m₁ ∈ (ProbComp.eval (adversary.find n choice.2 K)).support,
    m₁.length ≤ bound.2)

/-- **Conditional concrete transfer step (not a self-contained concrete domain-extension reduction;
`#4088`, `#5285`)**: at security parameters `n ≥ 1` where `n ≤ blockLen n`, `1 ≤ maxBlocks n`, and
`maxBlocks n < 2 ^ n`, transfers a `Game.SuccWithin` bound `(CompWithin, ε)` on the compression
function `h` to `uowhfTreeHash h keyLen blockLen` with multiplicative loss
`dyadicSize ((n + 1) * maxBlocks n)`, assuming `hTarget` keeps message lengths strictly within the
`< 2 ^ n` tree capacity and embeds `uowhfTreeAdversary` into `CompWithin`. Computational callers
must use `Within` predicates that bound encoded machine descriptions rather than unbounded-control
step predicates or asymptotic `IsPPT`. -/
theorem succWithin_targetCollisionGame_uowhfTreeHash_of_reduction
    {CompResource TargetResource : Type*}
    {h : ℕ → List Bool → List Bool → List Bool}
    {keyLen blockLen maxBlocks : ℕ → ℕ}
    (hlen_h : ∀ n k x, k.length = keyLen n → x.length = 2 * blockLen n →
      (h n k x).length = blockLen n)
    (hge1 : ∀ n, 1 ≤ n → n ≤ blockLen n ∧ 1 ≤ maxBlocks n ∧ maxBlocks n < 2 ^ n)
    {CompWithin : ℕ → CompResource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → CompResource → ℝ≥0}
    (hComp : Game.SuccWithin
      (fun C n => ProbComp.eval
        (targetCollisionGame keyLen h (fun m x => x.length == 2 * blockLen m) C n))
      CompWithin ε)
    (mapRes : ℕ → TargetResource → CompResource)
    (hTarget : ∀ n r A, TargetWithin n r A →
      1 ≤ n ∧
      A.WithinMsgLen (fun m => (m + 1) * keyLen m) n (maxBlocks n, 2 ^ n - 1) ∧
      CompWithin n (mapRes n r) (uowhfTreeAdversary h keyLen blockLen maxBlocks A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * keyLen m)
          (uowhfTreeHash h keyLen blockLen) (fun _ _ => true) A n))
      TargetWithin
      (fun n r => (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) * ε n (mapRes n r)) :=
  fun n r A hw =>
    let ⟨hn, ⟨hm₀, hm₁⟩, hcomp⟩ := hTarget n r A hw
    let ⟨hM_ge, hB, hmax_lt⟩ := hge1 n hn
    (succProbability_targetCollisionGame_uowhfTreeHash_le A n hM_ge hB (hlen_h n)
      (fun c hc => ⟨hm₀ c hc, (hm₀ c hc).trans_lt hmax_lt⟩)
      (fun c hc K hK m₁ hm =>
        (hm₁ c hc K hK m₁ hm).trans_lt (Nat.sub_lt Nat.one_le_two_pow Nat.zero_lt_one))).trans
      (mul_le_mul_of_nonneg_left (hComp n (mapRes n r) _ hcomp) zero_le)

private theorem uowhfTreeLevels_headD_eq_of_getD_eq
    (h : ℕ → List Bool → List Bool → List Bool) (n κ M : ℕ) (keys : List (List Bool))
    {l₁ l₂ : List (List Bool)} (hlen : l₁.length = l₂.length) (hpow : 2 ^ keys.length ≤ l₁.length)
    (hget : ∀ i < 2 ^ keys.length, l₁.getD i [] = l₂.getD i []) :
    (uowhfTreeLevels h n κ M keys l₁).headD [] =
      (uowhfTreeLevels h n κ M keys l₂).headD [] := by
  induction keys generalizing l₁ l₂ with
  | nil =>
    simpa [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD] using
      hget 0 (by simp)
  | cons key ks ih =>
    simp only [List.length_cons, Nat.pow_succ] at hpow hget
    have h1 : 1 ≤ 2 ^ ks.length := Nat.one_le_two_pow
    have hgt : ¬ l₁.length ≤ 1 := by omega
    refine ih (by simp [length_uowhfTreeStep, hlen])
      (by simp only [length_uowhfTreeStep, hgt, ↓reduceIte]; omega) fun j hj => ?_
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    simp only [uowhfTreeStep, hgt, ↓reduceIte, ← hlen, List.getElem?_map,
      List.getElem?_range (show j < (l₁.length + 1) / 2 by omega), Option.map_some,
      Option.getD_some, uowhfPairInput, hget (2 * j) (by omega), hget (2 * j + 1) (by omega)]

/-- **Exact tree-capacity overflow collision (`> 2 ^ n` bits)**: for every compression function
`h`, key schedule `keyLen`, block schedule `blockLen`, security parameter `n : ℕ`, and key `K`,
`List.replicate (2 ^ n + 1) false` and `List.replicate (2 ^ n) false ++ [true]` have equal length
`2 ^ n + 1` and agree on the first `2 ^ n` leaf blocks, so `uowhfTreeHash` maps both to the exact
same digest (`top.headD []` discards the extra root). -/
theorem uowhfTreeHash_overflow_eq (h : ℕ → List Bool → List Bool → List Bool)
    (keyLen blockLen : ℕ → ℕ) (n : ℕ) (K : List Bool) :
    uowhfTreeHash h keyLen blockLen n K (List.replicate (2 ^ n + 1) false) =
      uowhfTreeHash h keyLen blockLen n K (List.replicate (2 ^ n) false ++ [true]) := by
  set m₀ := List.replicate (2 ^ n + 1) false
  set m₁ := List.replicate (2 ^ n) false ++ [true]
  have hm : m₀.length = m₁.length := by simp [m₀, m₁]
  simp only [uowhfTreeHash, hm]
  rw [uowhfTreeLevels_headD_eq_of_getD_eq h n (keyLen n) (blockLen n)
    (BitString.listRows n (keyLen n) K) (l₁ := uowhfLeaves (blockLen n) m₀)
    (l₂ := uowhfLeaves (blockLen n) m₁) (by simp [length_uowhfLeaves, hm])
    (by simp [length_uowhfLeaves, BitString.length_listRows, m₀]) fun i hi => by
      rw [BitString.length_listRows] at hi
      simp [uowhfLeaves, m₀, m₁, List.getD_eq_getElem?_getD, hi, hi.trans (Nat.lt_succ_self _)]]

/-- Explicit two-stage overflow finder outputting `0^{2^n + 1}` and `0^{2^n} ++ [true]` at
parameter `n`, exercising the `> 2 ^ n` tree-capacity boundary of `uowhfTreeHash` for arbitrary
compression functions `h`. -/
def treeOverflowFinder : TargetCollisionFinder where
  choose n := pure (List.replicate (2 ^ n + 1) false, [])
  find n _ _ := pure (List.replicate (2 ^ n) false ++ [true])

/-- `treeOverflowFinder` wins `targetCollisionGame` against `uowhfTreeHash` with probability `1`
at every security parameter `n : ℕ` and for every compression function `h`, showing that bounding
message lengths below `2 ^ n` in `succWithin_targetCollisionGame_uowhfTreeHash_of_reduction` is
sharp. Combine with `Game.SuccWithin.not_of_lt` to refute any admitting `(Within, ε)` with
`ε n r < 1`. -/
theorem succProbability_targetCollisionGame_uowhfTreeHash_overflow_eq_one
    (h : ℕ → List Bool → List Bool → List Bool) (keyLen blockLen : ℕ → ℕ) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * keyLen m)
          (uowhfTreeHash h keyLen blockLen) (fun _ _ => true) treeOverflowFinder n)) = 1 := by
  simp only [targetCollisionGame, treeOverflowFinder, ProbComp.eval_bind, ProbComp.eval_pure,
    pure_bind, BitString.eval_sampleList]
  exact Game.succProbability_bind_eq_of_support _ fun K _ =>
    Game.succProbability_eq_one_iff.mpr <| congrArg PMF.pure <| isCollision_eq_true_iff.mpr
      ⟨rfl, rfl, by simp [List.replicate_add], uowhfTreeHash_overflow_eq h keyLen blockLen n K⟩

/-- Constant-length uniform strict-PPT overflow finder targeting an arbitrary fixed parameter `n₀`
(`2 ^ n₀ + 1` bits): outputs `0^{2^n₀ + 1}` and `0^{2^n₀} ++ [true]`, demonstrating that at every
fixed `n₀` even a uniform strict-PPT adversary breaks `uowhfTreeHash` with probability `1` beyond
the `2 ^ n₀`-bit capacity. -/
def fixedTreeOverflowFinder (n₀ : ℕ) : TargetCollisionFinder where
  choose _ := pure (List.replicate (2 ^ n₀ + 1) false, [])
  find _ _ _ := pure (List.replicate (2 ^ n₀) false ++ [true])

/-- For every fixed `n₀ : ℕ`, `fixedTreeOverflowFinder n₀` is uniformly strict PPT in both
stages. -/
theorem isPPT_fixedTreeOverflowFinder (n₀ : ℕ) : (fixedTreeOverflowFinder n₀).IsPPT where
  choose := by realize_ppt [fixedTreeOverflowFinder]
  find := by realize_ppt [fixedTreeOverflowFinder]

/-- `fixedTreeOverflowFinder n₀` wins `targetCollisionGame` against `uowhfTreeHash` with
probability `1` at `n = n₀` for every compression function `h`. Combine with
`Game.SuccWithin.not_of_lt` to refute any admitting `(Within, ε)` with `ε n₀ r < 1`. -/
theorem succProbability_targetCollisionGame_uowhfTreeHash_fixedOverflow_eq_one
    (h : ℕ → List Bool → List Bool → List Bool) (keyLen blockLen : ℕ → ℕ) (n₀ : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * keyLen m)
          (uowhfTreeHash h keyLen blockLen) (fun _ _ => true)
          (fixedTreeOverflowFinder n₀) n₀)) = 1 :=
  succProbability_targetCollisionGame_uowhfTreeHash_overflow_eq_one h keyLen blockLen n₀

/-! ### Unconditional concrete CR vs. TCR separation (`targetedPairHash`) -/

/-- Separating keyed hash mapping `(k, m)` on `k.length`-bit inputs to `k` when `m = flipHeadBit k`
and to `m` otherwise (`BitString.listRow k.length 0 m`). Every key `k` has a colliding pair
`{k, flipHeadBit k}` (`collisionGame` is broken with probability `1` for `1 ≤ n`), whereas a
two-stage `TargetCollisionFinder` committing `m₀` before seeing `k` hits `{k, flipHeadBit k}` with
probability at most `2 / 2 ^ n` (and `0` at `n = 0`). -/
@[expose]
def targetedPairHash (k m : List Bool) : List Bool :=
  let mn := BitString.listRow k.length 0 m
  if mn == flipHeadBit k then k else mn

@[simp]
theorem length_targetedPairHash (k m : List Bool) :
    (targetedPairHash k m).length = k.length := by
  simp only [targetedPairHash]
  split_ifs <;> simp [BitString.length_listRow]

/-- Every key `k` collides on `(k, flipHeadBit k)` under `targetedPairHash` (including `k = []`,
where both inputs truncate to `[]`). -/
theorem targetedPairHash_self_eq_flipHeadBit (k : List Bool) :
    targetedPairHash k k = targetedPairHash k (flipHeadBit k) := by
  cases k with
  | nil => simp [targetedPairHash, flipHeadBit, BitString.listRow_zero]
  | cons b bs =>
    simp only [targetedPairHash, BitString.listRow_zero, BitString.ofFn_ofList rfl,
      BitString.ofFn_ofList (length_flipHeadBit_of_ne_nil (List.cons_ne_nil b bs)),
      beq_false_of_ne (flipHeadBit_ne_self (b :: bs)).symm, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]

private theorem targetedPairHash_collision_mem {n : ℕ}
    {k m₀ m₁ : List Bool} (hk : k.length = n) (hm₀ : m₀.length = n) (hm₁ : m₁.length = n)
    (hne : m₀ ≠ m₁) (hcol : targetedPairHash k m₀ = targetedPairHash k m₁) :
    k = m₀ ∨ k = flipHeadBit m₀ := by
  have hrow {m : List Bool} (hm : m.length = n) : BitString.listRow k.length 0 m = m := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList (hm.trans hk.symm)]
  simp only [targetedPairHash, hrow hm₀, hrow hm₁, beq_iff_eq] at hcol
  split_ifs at hcol with h₀ h₁ <;>
    first
    | exact Or.inl hcol.symm
    | exact Or.inr (h₀ ▸ (flipHeadBit_involutive fun h => hne (by grind)).symm)
    | grind

/-- **Unconditional concrete TCR security of `targetedPairHash`**: for every
`TargetCollisionFinder` (with no computational restriction) and every `n : ℕ`, the target collision
probability on `n`-bit inputs is at most `2 / 2 ^ n` (see
`succWithin_targetCollisionGame_targetedPairHash` for exact `0` at `n = 0`). -/
theorem succProbability_targetCollisionGame_targetedPairHash_le
    (adversary : TargetCollisionFinder) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame id (fun _ => targetedPairHash) (fun m x => x.length == m)
          adversary n)) ≤
      (2 : ℝ≥0) / (2 ^ n : ℝ≥0) := by
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_div (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]
  simp only [targetCollisionGame, id_eq, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList]
  refine PMF.bind_apply_le_on_support _ fun choice _ =>
    (PMF.bind_apply_mono_on_support _ (g := fun k =>
      PMF.pure (decide (k = choice.1 ∨ k = flipHeadBit choice.1))) true fun k hk =>
      PMF.bind_apply_le_on_support _ fun m₁ _ => ?_).trans <| by
        rw [PMF.bind_pure_decide_apply_true,
          show (2 : ℝ≥0∞) / 2 ^ n = 1 / 2 ^ n + 1 / 2 ^ n by
            rw [← ENNReal.add_div, one_add_one_eq_two]]
        exact (MeasureTheory.measure_union_le (μ := (BitString.uniformList n).toOuterMeasure)
          {choice.1} {flipHeadBit choice.1}).trans <| by
            simp only [PMF.toOuterMeasure_apply_singleton]
            exact add_le_add (BitString.uniformList_apply_le n _)
              (BitString.uniformList_apply_le n _)
  cases hcol : isCollision targetedPairHash (fun m x => x.length == m) n k choice.1 m₁
  · simp
  · obtain ⟨hm₀, hm₁, hne, heq⟩ := isCollision_eq_true_iff.mp hcol
    simp [targetedPairHash_collision_mem (BitString.length_of_mem_support_uniformList hk)
      (beq_iff_eq.mp hm₀) (beq_iff_eq.mp hm₁) hne heq]

/-- **Unconditional concrete `Game.SuccWithin` TCR security for `targetedPairHash`**: holds against
every resource predicate `Within` with bound `if n = 0 then 0 else 2 / 2 ^ n` (exact `0` at `n = 0`
since `[]` is the unique `0`-bit word). -/
theorem succWithin_targetCollisionGame_targetedPairHash
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame id (fun _ => targetedPairHash) (fun m x => x.length == m) A n))
      Within (fun n _ => if n = 0 then 0 else (2 : ℝ≥0) / (2 ^ n : ℝ≥0)) :=
  fun n _ A _ => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (succProbability_targetCollisionGame_eq_zero_of_inj A 0 fun _ _ _ hm₀ hm₁ _ => by
        grind).le
    · simpa only [hn.ne', ↓reduceIte] using
        succProbability_targetCollisionGame_targetedPairHash_le A n

/-- Explicit uniform strict-PPT collision finder breaking `targetedPairHash` in `collisionGame`:
on key `k`, return `(k, flipHeadBit k)`. -/
def targetedPairCollisionFinder : CollisionFinder :=
  fun _ k => pure (k, flipHeadBit k)

/-- `targetedPairCollisionFinder` is uniformly strict PPT. -/
theorem isPPT_targetedPairCollisionFinder :
    Probability.IsPPT (encProd encBits encBits) targetedPairCollisionFinder := by
  realize_ppt [targetedPairCollisionFinder]

/-- `targetedPairCollisionFinder` wins `collisionGame` against `targetedPairHash` with
probability `1` at every `n ≥ 1`. Combine with `Game.SuccWithin.not_of_lt` to refute any admitting
`(Within, ε)` with `ε n r < 1`. -/
theorem succProbability_collisionGame_targetedPairHash_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability
      (ProbComp.eval
        (collisionGame targetedPairHash (fun m x => x.length == m)
          targetedPairCollisionFinder n)) = 1 := by
  simp only [collisionGame, targetedPairCollisionFinder, ProbComp.eval_bind, ProbComp.eval_pure,
    pure_bind, BitString.eval_sampleList]
  exact Game.succProbability_bind_eq_of_support _ fun k hk =>
    Game.succProbability_eq_one_iff.mpr <| congrArg PMF.pure <| isCollision_eq_true_iff.mpr <|
      have hk_len := BitString.length_of_mem_support_uniformList hk
      ⟨beq_iff_eq.mpr hk_len,
        beq_iff_eq.mpr ((length_flipHeadBit_of_ne_nil
          (List.ne_nil_of_length_pos (hk_len ▸ hn))).trans hk_len),
        (flipHeadBit_ne_self k).symm, targetedPairHash_self_eq_flipHeadBit k⟩

/-! ### Unconditional concrete TCR vs. eTCR separation (`xorTargetHash id`) -/

/-- **Unconditional exact zero-error TCR security of `xorTargetHash id`**: for every
`TargetCollisionFinder` and every `n : ℕ`, `targetCollisionGame` against `xorTargetHash id` on
`n`-bit words has success probability `0` because `m ↦ k ⊕ m` is injective on `n`-bit words for
every fixed key `k`. -/
theorem succProbability_targetCollisionGame_xorTargetHash_id_eq_zero
    (adversary : TargetCollisionFinder) (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame id (xorTargetHash id)
          (fun m x => x.length == m) adversary n)) = 0 :=
  succProbability_targetCollisionGame_eq_zero_of_inj adversary n fun k m₀ m₁ hm₀ hm₁ heq => by
    simp only [xorTargetHash_apply, id_eq] at heq
    rw [BitString.listXor_pair_comm n k m₀, BitString.listXor_pair_comm n k m₁] at heq
    exact (BitString.listXor_pair_left_inj (beq_iff_eq.mp hm₀) (beq_iff_eq.mp hm₁) k).mp heq

/-- **Unconditional `Game.SuccWithin` zero-error TCR security for `xorTargetHash id`** against every
resource predicate `Within`. -/
theorem succWithin_targetCollisionGame_xorTargetHash_id
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame id (xorTargetHash id) (fun m x => x.length == m) A n))
      Within (fun _ _ => 0) :=
  fun n _ A _ => (succProbability_targetCollisionGame_xorTargetHash_id_eq_zero A n).le

/-- Explicit two-stage strict-PPT adversary refuting eTCR for `xorTargetHash id`: Stage 1 commits to
`0^n`, and Stage 2 outputs `(flipHeadBit k, flipHeadBit (0^n))`. -/
def flipPairEnhancedAdversary : EnhancedTargetCollisionFinder where
  choose n := pure (List.replicate n false, [])
  find n _ k := pure (flipHeadBit k, flipHeadBit (List.replicate n false))

/-- `flipPairEnhancedAdversary` is uniformly strict PPT in both stages. -/
theorem isPPT_flipPairEnhancedAdversary : flipPairEnhancedAdversary.IsPPT where
  choose := by realize_ppt [flipPairEnhancedAdversary]
  find := by realize_ppt [flipPairEnhancedAdversary]

private theorem listXor_flipHeadBit_both {n : ℕ} (hn : 1 ≤ n) {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) :
    BitString.listXor n [flipHeadBit u, flipHeadBit v] = BitString.listXor n [u, v] := by
  cases u <;> cases v <;> try grind
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [List.getElem_eq_getD, List.getElem_eq_getD,
    BitString.getD_listXor_pair _ _ _ _ (by simpa using hi),
    BitString.getD_listXor_pair _ _ _ _ (by simpa using hi)]
  cases i <;> simp [flipHeadBit]

/-- `flipPairEnhancedAdversary` wins `enhancedTargetCollisionGame` against `xorTargetHash id` with
probability `1` at every `n ≥ 1`. Combine with `Game.SuccWithin.not_of_lt` to refute any admitting
`(Within, ε)` with `ε n r < 1`. -/
theorem succProbability_enhancedTargetCollisionGame_xorTargetHash_id_eq_one
    {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability
      (ProbComp.eval
        (enhancedTargetCollisionGame id (xorTargetHash id) (fun m x => x.length == m)
          flipPairEnhancedAdversary n)) = 1 :=
  succProbability_enhancedTargetCollisionGame_pure_eq_one rfl (fun _ => rfl) fun k hk =>
    ⟨by simp, by simp [length_flipHeadBit_of_ne_nil, Nat.ne_of_gt hn],
      (length_flipHeadBit_of_ne_nil (List.ne_nil_of_length_pos (hk ▸ hn))).trans hk,
      fun h => flipHeadBit_ne_self k (Prod.mk.inj h).1,
      listXor_flipHeadBit_both hn hk List.length_replicate⟩

end Cslib.Crypto
