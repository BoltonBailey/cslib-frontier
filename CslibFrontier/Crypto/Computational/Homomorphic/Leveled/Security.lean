/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Basic
public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Security
public import CslibFrontier.Crypto.Computational.Basic
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Chosen-message reductions and IND-CPA security of acyclic leveled encryption

Every native two-stage adversary against the actual serialized leveled scheme has negligible
advantage, assuming base IND-CPA security, native base key generation and encryption, fixed
supported secret length, and an efficient unary depth budget. The public key includes the
complete encrypted-key chain, and message selection occurs after the adversary sees it.

`publicKeyGame` runs adaptive message selection after receiving the serialized key chain,
`zeroLinkAdversary` simulates the all-zero chain using the base challenge public key as its
initial public key, and `leveledAdversary` combines the two encrypted-link hybrid reductions
(`E.linkAdversary` for the `false` and message-swapped `true` challenge worlds) with the
dyadically weighted `zeroLinkAdversary` into a single two-stage base IND-CPA adversary. The
concrete loss is `4 * dyadicSize (2 * budget n) * dyadicSize (capacity n) ≤
16 * (2 * budget n + 1) * (capacity n + 1)` when every supported base secret key has the same
length `width ≤ capacity n`, matching Gentry's Theorem 4 ([Gentry2009], Section 2, p. 171) up
to a constant factor from power-of-two coin sampling and NAND-compiled depth `2 * d`, with
asymptotic `IsPPT` rather than a multiplicative runtime bound relative to the adversary (see
`CslibFrontier.Crypto.Computational.Homomorphic.Leveled.ExactSecurity` for the exact
`3 * (2 * budget n) * capacity n` uniform-index loss, its strict-PPT `sampleModNat` counterpart,
and explicit polynomial overhead bounds).

## Main definitions

* `Cslib.Crypto.Homomorphic.Leveled.publicKeyGame`: adaptive message selection on a public artifact.
* `Cslib.Crypto.Homomorphic.Leveled.zeroLinkAdversary`: the zero-link two-stage base reduction.
* `Cslib.Crypto.Homomorphic.Leveled.leveledAdversary`: the unified two-stage base reduction for the
  full leveled construction.
* `Cslib.Crypto.Homomorphic.Leveled.leveledSelectorGame`: the free-program view of the four
  branches of the unified base reduction.

## Main results

* `Cslib.Crypto.Homomorphic.Leveled.eval_keyGen_public`: the exact serialized public marginal.
* `Cslib.Crypto.Homomorphic.Leveled.eval_game_keyGen`: the actual scheme game is the real-chain
  public-artifact experiment.
* `Cslib.Crypto.Homomorphic.Leveled.eval_zeroLinkAdversary`: exact simulation of the zero-chain
  chosen-message experiment, including depth zero.
* `Cslib.Crypto.Homomorphic.Leveled.eval_leveledAdversary`: exact distributional decomposition of
  the unified base reduction `leveledAdversary`.
* `Cslib.Crypto.Homomorphic.Leveled.isPPT_leveledAdversary`: native admissibility of the unified
  leveled reduction.
* `Cslib.Crypto.Homomorphic.Leveled.advantage_scheme_eq_leveledAdversary`: exact concrete-security
  identity for `scheme D budget` via `leveledAdversary`.
* `Cslib.Crypto.Homomorphic.Leveled.advantage_scheme_le_mul_leveledAdversary`: concrete polynomial
  loss bound `16 * (2 * budget n + 1) * (capacity n + 1)` for `scheme D budget`.
* `Cslib.Crypto.Homomorphic.Leveled.publicKey_indistinguishable_zero`: the serialized public
  artifact is indistinguishable from its zero-link hybrid.
* `Cslib.Crypto.Homomorphic.Leveled.indCPA_keyGen`: security of the actual key generation and
  tagged encryption algorithms.
* `Cslib.Crypto.Homomorphic.Leveled.indCPA_scheme`: security of the actual depth-budgeted scheme.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2, Theorem 4][Gentry2009]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Section 11.2][BonehShoup2023]
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal Encryption

/-! ### Reduction constructions -/

/-- Choose both messages after seeing every public key and encrypted link, then give the tagged
challenge ciphertext to the guessing stage together with its unchanged saved state. -/
@[expose] def publicKeyGame (E : Scheme) (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ)
    (artifact : List (List Bool) × List (List (List Bool))) : ProbComp Bool := do
  let choice ← adversary.choose n (encPublicKey artifact)
  let ciphertext ← E.encrypt n (artifact.1.getD 0 [])
    (if bit then choice.msg₁ else choice.msg₀)
  adversary.guess n choice.state (false :: ciphertext)

/-- Simulate the all-zero chain using the challenge key as its initial public key. The unknown
challenge secret is never read or saved; only independently generated secrets supply lengths. -/
@[expose] def zeroLinkAdversary (E : Scheme) (depth : ℕ → ℕ)
    (adversary : Encryption.Adversary) : Encryption.Adversary where
  choose n challengePk := do
    let rest ← OracleComp.replicate (depth n) (E.keyGen n)
    let links ← E.encryptZeroKeyLinks n
      ((challengePk, (rest.headD ([], [])).2) :: rest)
    adversary.choose n (encPublicKey (challengePk :: rest.map Prod.fst, links))
  guess n state ciphertext := adversary.guess n state (false :: ciphertext)

/-- Prefix two selector bits onto the saved state of a chosen-message choice. -/
@[expose] def tagLeveledChoice (first second : Bool) (choice : Encryption.ChoiceOut Bool) :
    Encryption.ChoiceOut Bool :=
  ⟨choice.toMessagePair, first :: second :: choice.state⟩

/-- Swap the two challenge messages of a chosen-message choice while keeping its saved state. -/
@[expose] def swapLeveledChoice (choice : Encryption.ChoiceOut Bool) :
    Encryption.ChoiceOut Bool :=
  { msg₀ := choice.msg₁, msg₁ := choice.msg₀, state := choice.state }

/-- Fixed inactive choice for rejected dyadic coordinates or the unused selector branch. -/
@[expose] def rejectLeveledChoice : Encryption.ChoiceOut Bool :=
  { msg₀ := false, msg₁ := false, state := [true, true] }

/-- Unified two-stage base IND-CPA reduction for the acyclic leveled construction
([Gentry2009], Section 2, Theorem 4, p. 171, up to a constant factor in the loss;
the running-time clause is not formalized). Two fair selector bits choose between:
* `(false, false)`: the `false`-world encrypted-link reduction `E.linkAdversary`,
* `(false, true)`: the message-swapped `true`-world encrypted-link reduction `E.linkAdversary`,
* `(true, false)`: the zero-link reduction `zeroLinkAdversary`, weighted by the inverse dyadic
  grid size `(dyadicSize (depth n) * dyadicSize (capacity n))⁻¹` via `sampleDyadicCoin`,
* `(true, true)`: an inactive branch returning `false`. -/
@[expose] noncomputable def leveledAdversary (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) : Encryption.Adversary where
  choose n challengePk := do
    let first ← ProbComp.uniform Bool
    let second ← ProbComp.uniform Bool
    if first then
      if second then
        pure rejectLeveledChoice
      else
        let keepLink ← sampleDyadicCoin (depth n) 1
        let keepBit ← sampleDyadicCoin (capacity n) 1
        if keepLink then
          if keepBit then
            tagLeveledChoice true false <$>
              (zeroLinkAdversary E depth adversary).choose n challengePk
          else
            pure rejectLeveledChoice
        else
          pure rejectLeveledChoice
    else
      if second then
        (tagLeveledChoice false true ∘ swapLeveledChoice) <$>
          (E.linkAdversary depth capacity (publicKeyGame E adversary true)).choose n challengePk
      else
        tagLeveledChoice false false <$>
          (E.linkAdversary depth capacity (publicKeyGame E adversary false)).choose n challengePk
  guess n state ciphertext :=
    if state.headD true then
      if state.tail.headD true then
        pure false
      else
        (zeroLinkAdversary E depth adversary).guess n state.tail.tail ciphertext
    else
      if state.tail.headD true then
        (E.linkAdversary depth capacity (publicKeyGame E adversary true)).guess n
          state.tail.tail ciphertext
      else
        (E.linkAdversary depth capacity (publicKeyGame E adversary false)).guess n
          state.tail.tail ciphertext

/-! ### Exact game identities and concrete dyadic loss -/

/-- The actual key generator's public marginal is the serialized real-chain hybrid. -/
theorem eval_keyGen_public (E : Scheme) (n budget : ℕ) :
    (ProbComp.eval (keyGen E n budget)).map Prod.fst =
      (ProbComp.eval (E.publicKeyChainHybrid n (2 * budget) (2 * budget))).map encPublicKey := by
  rw [E.eval_publicKeyChainHybrid_depth]
  simp only [pmf_norm, keyGen, keyPair]

/-- The public artifact and tagged challenge in the actual scheme game agree with the real
chain experiment; intermediate and endpoint secrets remain hidden. -/
theorem eval_game_keyGen (E : Scheme) (budget : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game (fun n => keyGen E n (budget n)) (encrypt E)
      adversary bit n) =
      ProbComp.eval (E.publicKeyChainHybrid n (2 * budget n) (2 * budget n) >>=
        publicKeyGame E adversary bit n) := by
  rw [ProbComp.eval_bind, E.eval_publicKeyChainHybrid_depth]
  simp only [pmf_norm, Encryption.game, Encryption.gameOn, ↓reduceIte, keyGen, keyPair, encrypt,
    publicKeyGame, publicKeyDecoder_decode_enc]

/-- The zero-link base adversary simulates the entire adaptive chosen-message experiment.
When the chain is nonempty, a generated secret supplies the unknown first secret's length;
when it is empty, no secret length is used. -/
theorem eval_zeroLinkAdversary (E : Scheme) (depth : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (zeroLinkAdversary E depth adversary) bit n) =
      ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>=
        publicKeyGame E adversary bit n) := by
  simp only [pmf_norm, Encryption.game, Encryption.gameOn, ↓reduceIte, zeroLinkAdversary,
    Scheme.publicKeyChainHybrid_zero, Scheme.generateKeys, OracleComp.replicate_succ, publicKeyGame,
    List.map_cons, List.getD_cons_zero]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun first hfirst =>
    Probability.PMF.bind_congr_on_support _ _ _ fun rest hrest => ?_
  rcases rest with _ | ⟨second, tail⟩
  · rfl
  · have hsecond : second ∈ (ProbComp.eval (E.keyGen n)).support :=
      ((ProbComp.mem_support_replicate_iff (depth n) (E.keyGen n) (second :: tail)).mp
        hrest).2 second (by simp)
    dsimp only [List.headD_cons]
    rw [E.encryptZeroKeyLinks_cons_congr n (first.1, second.2) first (second :: tail)
      ((hwidth second hsecond).trans (hwidth first hfirst).symm)]

private theorem eval_tagLeveledChoice_false_false (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (do
      let keys ← E.keyGen n
      let choice ← tagLeveledChoice false false <$>
        (E.linkAdversary depth capacity (publicKeyGame E adversary false)).choose n keys.1
      let ciphertext ← E.encrypt n keys.1 (if bit then choice.msg₁ else choice.msg₀)
      (leveledAdversary E depth capacity adversary).guess n choice.state ciphertext) =
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.linkAdversary depth capacity (publicKeyGame E adversary false)) bit n) := by
  simp only [pmf_norm, Encryption.game, Encryption.gameOn, leveledAdversary, tagLeveledChoice,
    List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte, Function.comp_def]

private theorem eval_tagLeveledChoice_false_true (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (do
      let keys ← E.keyGen n
      let choice ← (tagLeveledChoice false true ∘ swapLeveledChoice) <$>
        (E.linkAdversary depth capacity (publicKeyGame E adversary true)).choose n keys.1
      let ciphertext ← E.encrypt n keys.1 (if bit then choice.msg₁ else choice.msg₀)
      (leveledAdversary E depth capacity adversary).guess n choice.state ciphertext) =
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.linkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n) := by
  cases bit <;>
    simp only [pmf_norm, Encryption.game, Encryption.gameOn, leveledAdversary, tagLeveledChoice,
      swapLeveledChoice, List.headD_cons, List.tail_cons, Bool.false_eq_true, Bool.not_false,
      Bool.not_true, ↓reduceIte, Function.comp_def]

private theorem eval_tagLeveledChoice_true_false (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (do
      let keys ← E.keyGen n
      let choice ← tagLeveledChoice true false <$>
        (zeroLinkAdversary E depth adversary).choose n keys.1
      let ciphertext ← E.encrypt n keys.1 (if bit then choice.msg₁ else choice.msg₀)
      (leveledAdversary E depth capacity adversary).guess n choice.state ciphertext) =
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (zeroLinkAdversary E depth adversary) bit n) := by
  simp only [pmf_norm, Encryption.game, Encryption.gameOn, leveledAdversary, tagLeveledChoice,
    List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte, Function.comp_def]

private theorem eval_rejectLeveledChoice (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (do
      let keys ← E.keyGen n
      let ciphertext ← E.encrypt n keys.1
        (if bit then rejectLeveledChoice.msg₁ else rejectLeveledChoice.msg₀)
      (leveledAdversary E depth capacity adversary).guess n rejectLeveledChoice.state ciphertext) =
    PMF.pure false := by
  simp only [leveledAdversary, rejectLeveledChoice, List.headD_cons, List.tail_cons, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-- The selector view of the base reduction: two fair bits choose a link game in either
challenge world, the zero-link game with its dyadic weight, or rejection. The `true`-world
link game swaps the challenge bit because the reduction swaps its two messages. -/
@[expose] noncomputable def leveledSelectorGame (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let first ← ProbComp.uniform Bool
  let second ← ProbComp.uniform Bool
  if first then
    if second then
      pure false
    else
      let keepLink ← sampleDyadicCoin (depth n) 1
      if keepLink then
        let keepBit ← sampleDyadicCoin (capacity n) 1
        if keepBit then
          Encryption.game E.keyGen E.encrypt (zeroLinkAdversary E depth adversary) bit n
        else pure false
      else pure false
  else
    if second then
      Encryption.game E.keyGen E.encrypt
        (E.linkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n
    else
      Encryption.game E.keyGen E.encrypt
        (E.linkAdversary depth capacity (publicKeyGame E adversary false)) bit n

/-- The unified base reduction's encryption game is the fair four-branch average over the
`false`-world `linkAdversary`, the message-swapped `true`-world `linkAdversary`, the dyadically
weighted `zeroLinkAdversary`, and an inactive rejecting branch. -/
theorem eval_leveledAdversary (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (leveledAdversary E depth capacity adversary) bit n) =
      ProbComp.eval (leveledSelectorGame E depth capacity adversary bit n) := by
  simp only [leveledSelectorGame, apply_ite (ProbComp.eval (α := Bool)),
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  dsimp only [Encryption.game, Encryption.gameOn]
  conv_lhs =>
    enter [1, 2, keys, 1]
    dsimp only [leveledAdversary]
  simp only [bind_assoc, ProbComp.eval_bind, ProbComp.eval_uniform]
  pmf_swap with first second
  cases first <;> cases second
  · simpa only [Bool.false_eq_true, ↓reduceIte, Encryption.game, Encryption.gameOn,
      ProbComp.eval_bind] using eval_tagLeveledChoice_false_false E depth capacity adversary bit n
  · simpa only [Bool.false_eq_true, ↓reduceIte, Encryption.game, Encryption.gameOn,
      ProbComp.eval_bind] using eval_tagLeveledChoice_false_true E depth capacity adversary bit n
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
    pmf_swap with keepLink
    cases keepLink
    · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      rw [← PMF.bind_const (ProbComp.eval (sampleDyadicCoin (capacity n) 1)) (PMF.pure false),
        PMF.bind_comm]
      congr 1 with _ : 1
      simpa only [ProbComp.eval_bind] using
        eval_rejectLeveledChoice E depth capacity adversary bit n
    · simp only [↓reduceIte]
      pmf_swap with keepBit
      cases keepBit
      · simpa only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
          ProbComp.eval_bind] using eval_rejectLeveledChoice E depth capacity adversary bit n
      · simpa only [↓reduceIte, Encryption.game, Encryption.gameOn, ProbComp.eval_bind] using
          eval_tagLeveledChoice_true_false E depth capacity adversary bit n
  · simpa only [↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_bind] using
      eval_rejectLeveledChoice E depth capacity adversary bit n

private theorem succProbability_uniform_bool (f : Bool → Game) :
    (Game.succProbability ((PMF.uniformOfFintype Bool).bind f) : ℝ) =
      ((Game.succProbability (f false) : ℝ) + Game.succProbability (f true)) / 2 := by
  rw [Game.succProbability_uniform]
  simp [add_comm]

private theorem succProbability_sampleDyadicCoin_one (bound : ℕ) (game : Game) :
    (dyadicSize bound : ℝ) *
      Game.succProbability ((ProbComp.eval (sampleDyadicCoin bound 1)).bind fun keep =>
        if keep then game else PMF.pure false) =
    Game.succProbability game := by
  have hpos : (dyadicSize bound : ℝ) ≠ 0 := by exact_mod_cast (dyadicSize_pos bound).ne'
  have hmin : min (dyadicSize bound) 1 = 1 :=
    Nat.min_eq_right ((by decide : 1 ≤ 2).trans (two_le_dyadicSize bound))
  rw [Game.coe_succProbability, Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, PMF.pure_apply, Bool.true_eq_false,
    ENNReal.toReal_zero, mul_zero, add_zero, ProbComp.eval_sampleDyadicCoin_true_toReal,
    hmin, Nat.cast_one, Game.coe_succProbability, one_div]
  rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

/-- The selector experiment's scaled acceptance probability is the sum of its two
dyadic-grid-scaled `linkAdversary` acceptance probabilities and the `zeroLinkAdversary`
acceptance probability. -/
theorem succProbability_leveledSelectorGame (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    4 * (dyadicSize (depth n) : ℝ) * dyadicSize (capacity n) *
      Game.succProbability (ProbComp.eval
        (leveledSelectorGame E depth capacity adversary bit n)) =
    (dyadicSize (depth n) : ℝ) * dyadicSize (capacity n) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversary depth capacity (publicKeyGame E adversary false)) bit n)) +
    (dyadicSize (depth n) : ℝ) * dyadicSize (capacity n) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n)) +
    Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (zeroLinkAdversary E depth adversary) bit n)) := by
  simp only [leveledSelectorGame, apply_ite (ProbComp.eval (α := Bool)),
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [succProbability_uniform_bool, succProbability_uniform_bool,
    succProbability_uniform_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Game.succProbability, PMF.pure_apply,
    Bool.true_eq_false, ENNReal.toNNReal_zero, NNReal.coe_zero, add_zero]
  have hprod := (mul_assoc (dyadicSize (depth n) : ℝ) (dyadicSize (capacity n)) _).trans <|
    (mul_left_comm (dyadicSize (depth n) : ℝ) (dyadicSize (capacity n)) _).trans <|
      (congrArg ((dyadicSize (capacity n) : ℝ) * ·)
        (succProbability_sampleDyadicCoin_one (depth n) _)).trans
        (succProbability_sampleDyadicCoin_one (capacity n)
          (ProbComp.eval (Encryption.game E.keyGen E.encrypt
            (zeroLinkAdversary E depth adversary) bit n)))
  simp only [Game.succProbability] at hprod
  rw [← hprod]
  exact (fun x y a b c : ℝ => by ring : ∀ x y a b c : ℝ,
    4 * x * y * (((a + b) / 2 + c / 2) / 2) = x * y * a + x * y * b + x * y * c) _ _ _ _ _

/-- The unified base reduction has the selector experiment's exact weighted acceptance law. -/
theorem succProbability_leveledAdversary (E : Scheme) (depth capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    4 * (dyadicSize (depth n) : ℝ) * dyadicSize (capacity n) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (leveledAdversary E depth capacity adversary) bit n)) =
    (dyadicSize (depth n) : ℝ) * dyadicSize (capacity n) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversary depth capacity (publicKeyGame E adversary false)) bit n)) +
    (dyadicSize (depth n) : ℝ) * dyadicSize (capacity n) *
      Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (E.linkAdversary depth capacity (publicKeyGame E adversary true)) (!bit) n)) +
    Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (zeroLinkAdversary E depth adversary) bit n)) := by
  rw [eval_leveledAdversary]
  exact succProbability_leveledSelectorGame E depth capacity adversary bit n

/-- The signed chosen-message gap of the actual serialized leveled scheme equals the exact
dyadic loss `4 * dyadicSize (2 * budget n) * dyadicSize (capacity n)` times the signed gap of
`leveledAdversary` against the base encryption scheme ([Gentry2009], Section 2, Theorem 4,
p. 171, up to a constant factor in the loss;
the running-time clause is not formalized). -/
theorem gap_leveledAdversary (E : Scheme) (budget capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    (Game.succProbability (ProbComp.eval
      (Encryption.game (fun n => keyGen E n (budget n)) (encrypt E) adversary false n)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (Encryption.game (fun n => keyGen E n (budget n)) (encrypt E) adversary true n)) =
    4 * (dyadicSize (2 * budget n) : ℝ) * dyadicSize (capacity n) *
      (Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (leveledAdversary E (fun n => 2 * budget n) capacity adversary) false n)) -
        Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (leveledAdversary E (fun n => 2 * budget n) capacity adversary) true n))) := by
  rw [eval_game_keyGen E budget adversary false n, eval_game_keyGen E budget adversary true n]
  have hlinkFalse := E.publicKeyChainHybrid_gap_linkAdversary (fun n => 2 * budget n) capacity
    (publicKeyGame E adversary false) n width hwidth hcapacity
  have hlinkTrue := E.publicKeyChainHybrid_gap_linkAdversary (fun n => 2 * budget n) capacity
    (publicKeyGame E adversary true) n width hwidth hcapacity
  have hzeroFalse := eval_zeroLinkAdversary E (fun n => 2 * budget n) adversary false n width hwidth
  have hzeroTrue := eval_zeroLinkAdversary E (fun n => 2 * budget n) adversary true n width hwidth
  have hlevFalse := succProbability_leveledAdversary E (fun n => 2 * budget n) capacity
    adversary false n
  have hlevTrue := succProbability_leveledAdversary E (fun n => 2 * budget n) capacity
    adversary true n
  simp only [Bool.not_false, Bool.not_true, hzeroFalse, hzeroTrue] at hlevFalse hlevTrue
  rw [mul_sub, hlevFalse, hlevTrue]
  linear_combination hlinkFalse - hlinkTrue

/-- Exact unsigned concrete-security identity for the actual serialized leveled scheme:
its chosen-message advantage equals `4 * dyadicSize (2 * budget n) * dyadicSize (capacity n)`
times the base chosen-message advantage of `leveledAdversary` ([Gentry2009], Section 2,
Theorem 4, p. 171, up to a constant factor in the loss;
the running-time clause is not formalized). -/
theorem advantage_game_eq_leveledAdversary (E : Scheme) (budget capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Encryption.advantage
      (Encryption.game (fun n => keyGen E n (budget n)) (encrypt E) adversary) n =
    4 * (dyadicSize (2 * budget n) : ℝ≥0) * dyadicSize (capacity n) *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (leveledAdversary E (fun n => 2 * budget n) capacity adversary)) n := by
  exact Game.advantage_eq_mul_of_sub_eq <| by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] using
      gap_leveledAdversary E budget capacity adversary n width hwidth hcapacity

/-- Polynomial concrete-security bound for the actual serialized leveled scheme in terms of
the chain length `2 * budget n` and secret-width bound `capacity n`: rounding both dyadic
ranges via `dyadicSize_le` bounds the single-adversary reduction loss by
`16 * (2 * budget n + 1) * (capacity n + 1)` ([Gentry2009], Section 2, Theorem 4, p. 171, up to
a constant factor in the loss; the running-time clause is not formalized). -/
theorem advantage_game_le_mul_leveledAdversary (E : Scheme) (budget capacity : ℕ → ℕ)
    (adversary : Encryption.Adversary) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Encryption.advantage
      (Encryption.game (fun n => keyGen E n (budget n)) (encrypt E) adversary) n ≤
    16 * (2 * budget n + 1 : ℝ≥0) * (capacity n + 1) *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (leveledAdversary E (fun n => 2 * budget n) capacity adversary)) n := by
  rw [advantage_game_eq_leveledAdversary E budget capacity adversary n width hwidth hcapacity]
  have hdepth : (dyadicSize (2 * budget n) : ℝ≥0) ≤ 2 * (2 * budget n + 1) := by
    exact_mod_cast dyadicSize_le (2 * budget n)
  have hcap : (dyadicSize (capacity n) : ℝ≥0) ≤ 2 * (capacity n + 1) := by
    exact_mod_cast dyadicSize_le (capacity n)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hdepth zero_le) hcap zero_le zero_le) zero_le).trans_eq
    ((fun a b c : ℝ≥0 => by ring : ∀ a b c : ℝ≥0, 4 * (2 * a) * (2 * b) * c = 16 * a * b * c)
      _ _ _)

/-! ### Native efficiency of reductions -/

section ReductionPolyTime

variable {E : Scheme}
  (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)

include hencrypt hadversary

/-- Both stages of the adversary run after complete public-artifact serialization. -/
theorem isPPTOn_publicKeyGame (bit : Bool) :
    IsPPTOn (encProd encUnary encPublicKey) encBool
      (fun p => publicKeyGame E adversary bit p.1 p.2) := by
  realize_ppt [publicKeyGame, encPublicKey]

/-- The all-zero simulation is strict PPT with the parameter, complete input public key and
saved state charged. The supported-width hypothesis is needed only for the semantic proof. -/
theorem isPPT_zeroLinkAdversary
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    {depth : ℕ → ℕ} (hdepth : ComputableInPolyTime depth encUnary encUnary) :
    (zeroLinkAdversary E depth adversary).IsPPT := by
  have _ : IsPPTOn (encProd encUnary encBits) (encList (encProd encBits encBits))
      (fun p => OracleComp.replicate (depth p.1) (E.keyGen p.1)) := by realize_ppt
  refine ⟨by realize_ppt [zeroLinkAdversary, encPublicKey], by realize_ppt [zeroLinkAdversary]⟩

omit hencrypt hadversary in
/-- Prepending the two selector bits to a chosen message pair's saved state is polynomial time. -/
theorem computableInPolyTime_tagLeveledChoice (first second : Bool) :
    ComputableInPolyTime (tagLeveledChoice first second)
      (Encryption.encChoiceOut encBool) (Encryption.encChoiceOut encBool) := by
  realize_ppt [tagLeveledChoice]

omit hencrypt hadversary in
/-- Swapping the two chosen messages is polynomial time. -/
theorem computableInPolyTime_swapLeveledChoice :
    ComputableInPolyTime swapLeveledChoice
      (Encryption.encChoiceOut encBool) (Encryption.encChoiceOut encBool) := by
  realize_ppt [swapLeveledChoice]

/-- The unified leveled reduction is native strict PPT: its message selection charges both
selector coins, the dyadic index coins, and the selected sub-reduction (`zeroLinkAdversary` or
`E.linkAdversary`), while its guessing stage inspects the two prefix bits and charges the
forwarded saved state and challenge ciphertext. -/
theorem isPPT_leveledAdversary
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    {depth capacity : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (leveledAdversary E depth capacity adversary).IsPPT := by
  have _ := computableInPolyTime_tagLeveledChoice
  have _ := computableInPolyTime_swapLeveledChoice
  have hzero := isPPT_zeroLinkAdversary hencrypt hadversary hkeyGen hdepth
  have hlinkFalse := Scheme.isPPT_linkAdversary hkeyGen hencrypt
    (isPPTOn_publicKeyGame hencrypt hadversary false) hdepth hcapacity
  have hlinkTrue := Scheme.isPPT_linkAdversary hkeyGen hencrypt
    (isPPTOn_publicKeyGame hencrypt hadversary true) hdepth hcapacity
  refine ⟨by realize_ppt [leveledAdversary, rejectLeveledChoice],
    by realize_ppt [leveledAdversary]⟩

end ReductionPolyTime

/-! ### Scheme-level concrete and asymptotic IND-CPA security -/

/-- Exact chosen-message advantage of the depth-budgeted scheme `scheme D budget` in terms of
the unified two-stage base reduction `leveledAdversary`, when every base secret key in the support
of `E.keyGen n` has the same length `width ≤ capacity n` ([Gentry2009], Section 2, Theorem 4,
p. 171, up to a constant factor in the loss; see `ExactSecurity.lean` for the exact
`3 * (2 * budget n) * capacity n` factor and explicit polynomial overhead bounds). -/
theorem advantage_scheme_eq_leveledAdversary {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (budget capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Encryption.advantage (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt
      adversary) n =
    4 * (dyadicSize (2 * budget n) : ℝ≥0) * dyadicSize (capacity n) *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (leveledAdversary E (fun n => 2 * budget n) capacity adversary)) n :=
  advantage_game_eq_leveledAdversary E budget capacity adversary n width hwidth hcapacity

/-- Polynomial concrete-security bound for the depth-budgeted scheme `scheme D budget` with
explicit factor `16 * (2 * budget n + 1) * (capacity n + 1)`, when every base secret key in the
support of `E.keyGen n` has the same length `width ≤ capacity n` ([Gentry2009], Section 2,
Theorem 4, p. 171, up to a constant factor in the loss; see `ExactSecurity.lean` for the exact
`3 * (2 * budget n) * capacity n` factor and explicit polynomial overhead bounds). -/
theorem advantage_scheme_le_mul_leveledAdversary {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (budget capacity : ℕ → ℕ) (adversary : Encryption.Adversary) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Encryption.advantage (Encryption.game (scheme D budget).keyGen (scheme D budget).encrypt
      adversary) n ≤
    16 * (2 * budget n + 1 : ℝ≥0) * (capacity n + 1) *
      Encryption.advantage (Encryption.game E.keyGen E.encrypt
        (leveledAdversary E (fun n => 2 * budget n) capacity adversary)) n :=
  advantage_game_le_mul_leveledAdversary E budget capacity adversary n width hwidth hcapacity

section AsymptoticSecurity

variable {E : Scheme}
  (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
  (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
  (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {width budget : ℕ → ℕ}
  (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
  (hbudget : ComputableInPolyTime budget encUnary encUnary)

include hsecure hkeyGen hencrypt hwidth hbudget

/-- The actual serialized public key is computationally indistinguishable from the same
independent public keys with equal-length zero plaintexts in every encrypted link. -/
theorem publicKey_indistinguishable_zero :
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (keyGen E n (budget n))).map Prod.fst)
      (fun n => (ProbComp.eval (E.publicKeyChainHybrid n (2 * budget n) 0)).map encPublicKey) := by
  intro adversary hadversary
  have h := Scheme.negligible_publicKeyChainHybrid hsecure hkeyGen hencrypt hwidth
    (depth := fun n => 2 * budget n) (by realize_ppt)
    (test := fun n artifact => adversary n (encPublicKey artifact)) (by realize_ppt)
  simpa only [eval_keyGen_public, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
    Function.comp_def, ProbComp.eval_bind] using h

/-- The actual serialized acyclic public key and fresh tagged encryption preserve IND-CPA.
Both adversary stages are uniform strict PPT, with arbitrary polynomial saved state. -/
theorem indCPA_keyGen :
    Encryption.INDCPA (fun n => keyGen E n (budget n)) (encrypt E) := by
  intro adversary hadversary
  obtain ⟨c, d, hcapacity, hbound⟩ := Encryption.exists_keyLength_bound hkeyGen
  have hwidth_le (n : ℕ) : width n ≤ c * (n + 1) ^ d := by
    obtain ⟨keys, hkeys⟩ := (ProbComp.eval (E.keyGen n)).support_nonempty
    exact (Nat.le_add_left _ _).trans (hwidth n keys hkeys ▸ hbound n keys hkeys)
  have hdepth : ComputableInPolyTime (fun n => 2 * budget n) encUnary encUnary := by realize_ppt
  have hneg := hsecure _ (isPPT_leveledAdversary hencrypt hadversary hkeyGen hdepth hcapacity)
  negligible using fun n =>
    advantage_game_le_mul_leveledAdversary E budget (fun n => c * (n + 1) ^ d) adversary n
      (width n) (hwidth n) (hwidth_le n)

/-- The actual depth-budgeted scheme is IND-CPA secure. The decryption circuit family identifies
the scheme but supplies no security premise; only base security and the stated native hypotheses
are used. -/
theorem indCPA_scheme {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth) :
    Encryption.INDCPA (scheme D budget).keyGen (scheme D budget).encrypt :=
  indCPA_keyGen hsecure hkeyGen hencrypt hwidth hbudget

end AsymptoticSecurity

end Cslib.Crypto.Homomorphic.Leveled
