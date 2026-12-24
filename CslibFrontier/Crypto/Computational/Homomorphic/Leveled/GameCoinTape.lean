/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PairSampler.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Complete modular leveled game replay, parameters and paid sampling machines

This module assembles saved-tape replay for the full modular leveled IND-CPA reduction:

* Tagged choice and guessing dispatch (`modLeveledChooseCoins`, `modLeveledGuessCoins`) preserving
  the original three-way modular selector, message swap, and zero-range fallback.
* Complete base-game replay (`modLeveledGameCoins`, `modLeveledGameCoinBudget`), strict-PPT
  overhead realization (`exists_modLeveledGame_coin_evaluator`), and intermediate support laws
  on exactly allocated tapes.
* Structured replay parameters (`ModLeveledPrimitiveParameters`, `ModLeveledChoiceJob`,
  `ModLeveledGameParameters`), stage composition (`ModLeveledGameParameters.computableInO_replay`),
  and paid fair-coin sampling machines (`modLeveledGameMachine_spec`,
  `exists_modLeveledGameMachine`, `exists_modLeveledGameMachine_of_allocated`).

## Main definitions

* `Cslib.Crypto.Homomorphic.Leveled.modLeveledGuessCoins`,
  `Cslib.Crypto.Homomorphic.Leveled.modLeveledChooseCoins`: tagged modular dispatch replay.
* `Cslib.Crypto.Homomorphic.Leveled.modLeveledChooseCoinBudget`,
  `Cslib.Crypto.Homomorphic.Leveled.modLeveledGameCoinBudget`,
  `Cslib.Crypto.Homomorphic.Leveled.modLeveledGameCoins`: complete allocated game budgets and
  deterministic replay.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledPrimitiveParameters`,
  `Cslib.Crypto.Homomorphic.Leveled.ModLeveledChoiceJob`,
  `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters`,
  `Cslib.Crypto.Homomorphic.Leveled.ModLeveledAllocatedTape`: structured replay metadata and
  allocated-tape inputs.

## Main results

* `Cslib.Crypto.Homomorphic.Leveled.modLeveledAdversary_choose_support`: tagged choice support.
* `Cslib.Crypto.Homomorphic.Leveled.eval_game_modLeveledAdversary_eq_map_coins`: exact game
  distribution in either challenge world from bounded component laws.
* `Cslib.Crypto.Homomorphic.Leveled.exists_modLeveledGame_coin_evaluator`: native complete replay
  and polynomial allocation from strict-PPT components.
* `Cslib.Crypto.Homomorphic.Leveled.modLeveledGameCoins_intermediate_support`: supported
  intermediates on an allocated tape.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.computableInO_replay`: outer
  linear-overhead stage composition.
* `Cslib.Crypto.Homomorphic.Leveled.exists_modLeveledGameMachine`,
  `Cslib.Crypto.Homomorphic.Leveled.exists_modLeveledGameMachine_of_allocated`: native paid
  sampling-and-replay machines.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM
open scoped Encryption

/-! ### Tagged modular adversary replay -/

/-- The original selector preserves one of the three tagged branch supports, or rejects.
The second encrypted-link branch swaps its messages before tagging; the saved state is retained. -/
theorem modLeveledAdversary_choose_support (E : Scheme) (adversary : Encryption.Adversary)
    (coins depth capacity : ℕ → ℕ) (n : ℕ) (challengePk : List Bool)
    (choice : Encryption.ChoiceOut Bool)
    (hchoice : choice ∈ (ProbComp.eval
      ((modLeveledAdversary E coins depth capacity adversary).choose n challengePk)).support) :
    choice = rejectLeveledChoice ∨
      (∃ chosen, chosen ∈ (ProbComp.eval ((E.modLinkAdversary coins depth capacity
        (publicKeyGame E adversary false)).choose n challengePk)).support ∧
        choice = tagLeveledChoice false false chosen) ∨
      (∃ chosen, chosen ∈ (ProbComp.eval ((E.modLinkAdversary coins depth capacity
        (publicKeyGame E adversary true)).choose n challengePk)).support ∧
        choice = tagLeveledChoice false true (swapLeveledChoice chosen)) ∨
      ∃ chosen, chosen ∈ (ProbComp.eval
        ((zeroLinkAdversary E depth adversary).choose n challengePk)).support ∧
        choice = tagLeveledChoice true false chosen := by
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · supp_cases hchoice [modLeveledAdversary, hpos] with ⟨hop, _, hchoice⟩
    split at hchoice
    · supp_cases hchoice with ⟨chosen, hchosen, rfl⟩
      exact Or.inr (Or.inl ⟨chosen, hchosen, rfl⟩)
    · split at hchoice
      · supp_cases hchoice with ⟨chosen, hchosen, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨chosen, hchosen, rfl⟩))
      · supp_cases hchoice with ⟨reverseIndex, _, bitIndex, _, hchoice⟩
        rw [← ite_and] at hchoice
        split_ifs at hchoice
        · supp_cases hchoice with ⟨chosen, hchosen, rfl⟩
          exact .inr (.inr (.inr ⟨chosen, hchosen, rfl⟩))
        · supp_cases hchoice
          exact .inl rfl
  · supp_cases hchoice [modLeveledAdversary, hpos] with ⟨chosen, hchosen, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨chosen, hchosen, rfl⟩))

/-- Replay the original tagged dispatch. The zero-link branch uses a prefix of the allocated
guess tape; the two link branches retain their original internal public-key-game world. -/
@[expose] def modLeveledGuessCoins
    (evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (n capacity encCoins chooseCoins guessCoins : ℕ) (state challenge : List Bool) :
    List Bool → Bool := fun tape =>
  if state.headD true then
    if state.tail.headD true then false
    else evaluateGuess (n, state.tail.tail, false :: challenge) (tape.take guessCoins)
  else if state.tail.headD true then
    Scheme.guessLinkCoins evaluateEncrypt
      (publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess true chooseCoins encCoins)
      n encCoins capacity state.tail.tail challenge tape
  else
    Scheme.guessLinkCoins evaluateEncrypt
      (publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess false chooseCoins encCoins)
      n encCoins capacity state.tail.tail challenge tape

/-- Both encrypted-link worlds and the zero-link branch realize the same allocated guess
budget on actual supported choices. The supplied challenge only needs its proved size bound. -/
theorem eval_modLeveledAdversary_guess_eq_map_coins (E : Scheme)
    (adversary : Encryption.Adversary) (coins depth capacity : ℕ → ℕ)
    (evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (n pkBound encCoins chooseCoins guessCoins : ℕ) {ctBound stateBound : ℕ}
    (target : List Bool × List Bool)
    (choice : Encryption.ChoiceOut Bool) (challenge : List Bool)
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
      key.1.length ≤ pkBound ∧ key.2.length ≤ capacity n)
    (htarget : target ∈ (ProbComp.eval (E.keyGen n)).support)
    (hchoice : choice ∈ (ProbComp.eval
      ((modLeveledAdversary E coins depth capacity adversary).choose n target.1)).support)
    (hchallenge : challenge.length ≤ ctBound)
    (hencrypt : ∀ pk, pk.length ≤ pkBound → ∀ message,
      ProbComp.eval (E.encrypt n pk message) =
        (BitString.uniformList encCoins).map (evaluateEncrypt (n, pk, message)) ∧
      ∀ ciphertext ∈ (ProbComp.eval (E.encrypt n pk message)).support,
        ciphertext.length ≤ ctBound)
    (hchoose : ∀ artifact, (encPublicKey artifact).length ≤
        publicKeyLengthBound (depth n) (capacity n) pkBound ctBound →
      ProbComp.eval (adversary.choose n (encPublicKey artifact)) =
        (BitString.uniformList chooseCoins).map (evaluateChoose (n, encPublicKey artifact)) ∧
      ∀ chosen ∈ (ProbComp.eval (adversary.choose n (encPublicKey artifact))).support,
        chosen.state.length ≤ stateBound)
    (hguess : ∀ state ciphertext, state.length ≤ stateBound → ciphertext.length ≤ ctBound + 1 →
      ProbComp.eval (adversary.guess n state ciphertext) =
        (BitString.uniformList guessCoins).map (evaluateGuess (n, state, ciphertext))) :
    ProbComp.eval ((modLeveledAdversary E coins depth capacity adversary).guess n
      choice.state challenge) =
      (BitString.uniformList (leveledGuessCoinBudget (depth n) (capacity n)
        encCoins chooseCoins guessCoins)).map
        (modLeveledGuessCoins evaluateChoose evaluateEncrypt evaluateGuess n (capacity n)
          encCoins chooseCoins guessCoins choice.state challenge) := by
  unfold modLeveledGuessCoins
  have hlink {bit : Bool} {chosen}
      (hchosen : chosen ∈ (ProbComp.eval ((E.modLinkAdversary coins depth capacity
        (publicKeyGame E adversary bit)).choose n target.1)).support) :=
    E.eval_modLinkAdversary_guess_eq_map_coins_of_bounds adversary coins depth capacity
      evaluateChoose evaluateEncrypt evaluateGuess bit n pkBound encCoins chooseCoins guessCoins
      target challenge chosen hkeys htarget hchosen hchallenge hencrypt hchoose hguess
  rcases modLeveledAdversary_choose_support E adversary coins depth capacity n target.1
    choice hchoice with rfl | ⟨chosen, hchosen, rfl⟩ | ⟨chosen, hchosen, rfl⟩ |
      ⟨chosen, hchosen, rfl⟩
  · simp only [modLeveledAdversary, leveledAdversary, rejectLeveledChoice,
      ProbComp.eval_pure, List.headD_cons, List.tail_cons, ↓reduceIte,
      PMF.map, Function.comp_def, PMF.bind_const]
  · simpa only [modLeveledAdversary, leveledAdversary, tagLeveledChoice, List.headD_cons,
      List.tail_cons, Bool.false_eq_true, ↓reduceIte, Scheme.modLinkAdversary,
      Scheme.linkAdversary] using hlink hchosen
  · simpa only [modLeveledAdversary, leveledAdversary, tagLeveledChoice, swapLeveledChoice,
      List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte, Scheme.modLinkAdversary,
      Scheme.linkAdversary] using hlink hchosen
  · have hstate := zeroLinkAdversary_choose_state_length_le E adversary depth n
      (capacity n) pkBound ctBound stateBound target.1 (hkeys target htarget).1 hkeys
      (fun pk hpk message => (hencrypt pk hpk message).2)
      (fun artifact hbound => (hchoose artifact hbound).2) hchosen
    have hlaw := hguess chosen.state (false :: challenge) hstate (Nat.succ_le_succ hchallenge)
    have hbudget : guessCoins ≤ leveledGuessCoinBudget (depth n) (capacity n)
        encCoins chooseCoins guessCoins := by
      unfold leveledGuessCoinBudget
      omega
    rw [← BitString.uniformList_take hbudget, PMF.map_comp] at hlaw
    simpa only [modLeveledAdversary, leveledAdversary, zeroLinkAdversary, tagLeveledChoice,
      List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
      Function.comp_def] using hlaw

/-- Native replay of the tagged dispatch charges the complete saved word, challenge and tape,
including arbitrary malformed words. The small allocated seed law separately requires support. -/
@[fun_prop] theorem computableInPolyTime_modLeveledGuessCoins
    {evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
    {evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool}
    (hchoose : ComputableInPolyTime (fun (input, tape) => evaluateChoose input tape)
      encChooseCoinsInput (Encryption.encChoiceOut encBool))
    (hencrypt : ComputableInPolyTime (fun (input, tape) => evaluateEncrypt input tape)
      encBitEncryptionSeed encBits)
    (hguess : ComputableInPolyTime (fun (input, tape) => evaluateGuess input tape)
      encGuessCoinsInput encBool)
    {chooseCoins encCoins guessCoins capacity : ℕ → ℕ}
    (hchooseCoins : ComputableInPolyTime chooseCoins encUnary encUnary)
    (hencCoins : ComputableInPolyTime encCoins encUnary encUnary)
    (hguessCoins : ComputableInPolyTime guessCoins encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    {state challenge tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hstate : ComputableInPolyTime state input encBits)
    (hchallenge : ComputableInPolyTime challenge input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => modLeveledGuessCoins evaluateChoose evaluateEncrypt evaluateGuess
      (n a) (capacity (n a)) (encCoins (n a)) (chooseCoins (n a)) (guessCoins (n a))
        (state a) (challenge a) (tape a)) input encBool := by
  have _ (bit : Bool) := Scheme.computableInPolyTime_modLinkGuessCoins hchoose hencrypt hguess
    bit hchooseCoins hencCoins hcapacity hn
    (by realize_ppt : ComputableInPolyTime (fun a => (state a).tail.tail) input encBits)
    hchallenge htape
  realize_ppt [modLeveledGuessCoins]

/-- Replay the actual modular selector and the selected branch. Link branches use a prefix
of the common payload; zero-link branches discard the three selector blocks. No ideal uniform
three-way selector replaces binary decoding modulo three. -/
@[expose] def modLeveledChooseCoins
    (evaluateKey : ℕ → List Bool → List Bool × List Bool)
    (evaluateZero : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (n indexCoins depth capacity keyCoins : ℕ) (challengePk : List Bool) :
    List Bool → Encryption.ChoiceOut Bool := fun tape =>
  if 0 < depth ∧ 0 < capacity then
    let hop := min 3 (BitString.binaryValue (tape.take indexCoins) % 3)
    let remaining := tape.drop indexCoins
    if hop = 0 then
      tagLeveledChoice false false (Scheme.chooseModLinkCoins evaluateKey n indexCoins keyCoins
        depth capacity challengePk (remaining.take (2 * indexCoins + depth * keyCoins)))
    else if hop = 1 then
      tagLeveledChoice false true (swapLeveledChoice (Scheme.chooseModLinkCoins evaluateKey n
        indexCoins keyCoins depth capacity challengePk
        (remaining.take (2 * indexCoins + depth * keyCoins))))
    else
      let reverseIndex := min depth (BitString.binaryValue (remaining.take indexCoins) % depth)
      let rest := remaining.drop indexCoins
      let bitIndex := min capacity (BitString.binaryValue (rest.take indexCoins) % capacity)
      if reverseIndex = 0 then
        if bitIndex = 0 then
          tagLeveledChoice true false (evaluateZero (n, challengePk) (rest.drop indexCoins))
        else rejectLeveledChoice
      else rejectLeveledChoice
  else tagLeveledChoice true false (evaluateZero (n, challengePk) (tape.drop (3 * indexCoins)))

/-- With positive depth and capacity, a zero-link sampler law is needed only if an allocated
first selector block can select the third hop. An empty depth or capacity always selects it. -/
theorem eval_modLeveledAdversary_choose_eq_map_coins (E : Scheme)
    (adversary : Encryption.Adversary) (coins depth capacity : ℕ → ℕ)
    (evaluateKey : ℕ → List Bool → List Bool × List Bool)
    (evaluateZero : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (n keyCoins zeroCoins : ℕ) (challengePk : List Bool)
    (hkey : ProbComp.eval (E.keyGen n) =
      (BitString.uniformList keyCoins).map (evaluateKey n))
    (hzero : (¬(0 < depth n ∧ 0 < capacity n) ∨
      ∃ s : List Bool, s.length = coins n ∧ min 3 (BitString.binaryValue s % 3) ≠ 0 ∧
        min 3 (BitString.binaryValue s % 3) ≠ 1) →
      ProbComp.eval ((zeroLinkAdversary E depth adversary).choose n challengePk) =
      (BitString.uniformList zeroCoins).map (evaluateZero (n, challengePk)))
    (hfits : depth n * keyCoins ≤ zeroCoins) :
    ProbComp.eval ((modLeveledAdversary E coins depth capacity adversary).choose n challengePk) =
      (BitString.uniformList (3 * coins n + zeroCoins)).map
        (modLeveledChooseCoins evaluateKey evaluateZero n (coins n) (depth n) (capacity n)
          keyCoins challengePk) := by
  by_cases hpos : 0 < depth n ∧ 0 < capacity n
  · have hsize : 3 * coins n + zeroCoins = coins n + (2 * coins n + zeroCoins) := by omega
    rw [hsize, BitString.uniformList_add, PMF.map_bind]
    simp only [pmf_norm, modLeveledAdversary, hpos, and_self, ↓reduceIte, ProbComp.sampleModIndex,
      ProbComp.sampleModNat, ProbComp.sampleBinaryNat, BitString.eval_sampleList]
    have hbudget : 2 * coins n + depth n * keyCoins ≤ 2 * coins n + zeroCoins := by omega
    have hlaw (bit : Bool) := E.eval_modLinkAdversary_choose_eq_map_coins evaluateKey coins depth
      capacity (publicKeyGame E adversary bit) n keyCoins challengePk hkey
    simp only [← BitString.uniformList_take hbudget, PMF.map_comp] at hlaw
    peel_binds first
    have hlen1 := BitString.length_of_mem_support_uniformList first_mem
    simp only [modLeveledChooseCoins, hpos, and_self, ↓reduceIte,
      List.take_left' hlen1, List.drop_left' hlen1]
    by_cases hfirst : min 3 (BitString.binaryValue first % 3) = 0
    · simpa only [pmf_norm, hfirst, ↓reduceIte, Function.comp_def] using
        congrArg (PMF.map (tagLeveledChoice false false)) (hlaw false)
    · by_cases hsecond : min 3 (BitString.binaryValue first % 3) = 1
      · simpa only [pmf_norm, hfirst, hsecond, ↓reduceIte, Nat.one_ne_zero, Function.comp_def] using
          congrArg (PMF.map (tagLeveledChoice false true ∘ swapLeveledChoice)) (hlaw true)
      · have hsize2 : 2 * coins n + zeroCoins = coins n + (coins n + zeroCoins) := by omega
        simp only [pmf_norm, hfirst, hsecond, ↓reduceIte, BitString.eval_sampleList, hsize2]
        rw [BitString.uniformList_add]
        peel_binds second
        have hlen2 := BitString.length_of_mem_support_uniformList second_mem
        rw [BitString.uniformList_add]
        peel_binds third
        have hlen3 := BitString.length_of_mem_support_uniformList third_mem
        simp only [PMF.bind_map, Function.comp_def, List.take_left' hlen2, List.drop_left' hlen2,
          List.take_left' hlen3, List.drop_left' hlen3]
        have hz := hzero (Or.inr ⟨first, hlen1, hfirst, hsecond⟩)
        split_ifs <;>
          simp only [hz, ProbComp.eval_map, ProbComp.eval_pure, PMF.map, Function.comp_def,
            PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
  · have hz := hzero (Or.inl hpos)
    unfold modLeveledChooseCoins
    simp only [modLeveledAdversary, hpos, ↓reduceIte, ProbComp.eval_map, hz,
      ← BitString.uniformList_drop (3 * coins n) zeroCoins, PMF.map_comp]
    rfl

/-- The original modular dispatch is native polynomial time using binary remainders and
unary caps. The zero-link callback supplies its own already-certified actual replay. -/
@[fun_prop] theorem computableInPolyTime_modLeveledChooseCoins
    {evaluateKey : ℕ → List Bool → List Bool × List Bool}
    {evaluateZero : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
    (hkey : ComputableInPolyTime (fun (n, tape) => evaluateKey n tape)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hzero : ComputableInPolyTime (fun (input, tape) => evaluateZero input tape)
      encChooseCoinsInput (Encryption.encChoiceOut encBool))
    {α : Type} {input : α ↪ List Bool} {n indexCoins depth capacity keyCoins : α → ℕ}
    {challengePk tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hindexCoins : ComputableInPolyTime indexCoins input encUnary)
    (hdepth : ComputableInPolyTime depth input encUnary)
    (hcapacity : ComputableInPolyTime capacity input encUnary)
    (hkeyCoins : ComputableInPolyTime keyCoins input encUnary)
    (hpk : ComputableInPolyTime challengePk input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => modLeveledChooseCoins evaluateKey evaluateZero (n a)
      (indexCoins a) (depth a) (capacity a) (keyCoins a) (challengePk a) (tape a))
      input (Encryption.encChoiceOut encBool) := by
  have hrem := ComputableInPolyTime.bitsDropWithInput htape hindexCoins
  have hrest := ComputableInPolyTime.bitsDropWithInput hrem hindexCoins
  have hhop := computableInPolyTime_min_binaryValue_mod (.const 3)
    (ComputableInPolyTime.bitsTakeWithInput htape hindexCoins)
  have hrev := computableInPolyTime_min_binaryValue_mod hdepth
    (ComputableInPolyTime.bitsTakeWithInput hrem hindexCoins)
  have hbit := computableInPolyTime_min_binaryValue_mod hcapacity
    (ComputableInPolyTime.bitsTakeWithInput hrest hindexCoins)
  have hlink := Scheme.computableInPolyTime_chooseModLinkCoins hkey hn hindexCoins hkeyCoins
    hdepth hcapacity hpk (ComputableInPolyTime.bitsTakeWithInput hrem
      (((ComputableInPolyTime.const 2).unary_mul' hindexCoins).unary_add'
        (hdepth.unary_mul' hkeyCoins)))
  have hzero1 := (computableInPolyTime_tagLeveledChoice true false).comp
    (hzero.comp ((hn.prod hpk).prod (ComputableInPolyTime.bitsDropWithInput hrest hindexCoins)))
  have hzero2 := (computableInPolyTime_tagLeveledChoice true false).comp (hzero.comp
    ((hn.prod hpk).prod (ComputableInPolyTime.bitsDropWithInput htape
      ((ComputableInPolyTime.const 3).unary_mul' hindexCoins))))
  have hrej : ComputableInPolyTime (fun _ => rejectLeveledChoice) input
      (Encryption.encChoiceOut encBool) := .const rejectLeveledChoice
  have hpos : ComputableInPolyTime (fun a => decide (0 < depth a ∧ 0 < capacity a)) input encBool :=
    by realize_ppt
  simpa only [modLeveledChooseCoins, decide_eq_true_eq, Function.comp_def] using hpos.ite
    ((hhop.decide_eq' (.const 0)).ite
      ((computableInPolyTime_tagLeveledChoice false false).comp hlink)
      ((hhop.decide_eq' (.const 1)).ite ((computableInPolyTime_tagLeveledChoice false true).comp
        (computableInPolyTime_swapLeveledChoice.comp hlink))
        ((hrev.decide_eq' (.const 0)).ite
          ((hbit.decide_eq' (.const 0)).ite hzero1 hrej) hrej))) hzero2

/-! ### Complete modular game replay and strict-PPT realization -/

/-- Three modular selector blocks, generated keys, padded zero-link encryptions and one
adversary choice. This differs from the two-bit selector and logarithmic dyadic allocation. -/
@[expose] def modLeveledChooseCoinBudget
    (indexCoins depth capacity keyCoins encCoins chooseCoins : ℕ) : ℕ :=
  3 * indexCoins + (depth * keyCoins + (depth * capacity * encCoins + chooseCoins))

/-- The actual base-game key generation and challenge encryption surround the complete
modular adversary. These are allocated padded tapes, not a claim that every branch uses all bits. -/
@[expose] def modLeveledGameCoinBudget
    (indexCoins depth capacity keyCoins encCoins chooseCoins guessCoins : ℕ) : ℕ :=
  keyCoins + (modLeveledChooseCoinBudget indexCoins depth capacity keyCoins encCoins chooseCoins +
    (encCoins + leveledGuessCoinBudget depth capacity encCoins chooseCoins guessCoins))

/-- Replay the existing complete modular base IND-CPA game from disjoint blocks, preserving
the selected challenge message and the actual tagged saved state. Both challenge worlds use
the same layout. -/
@[expose] def modLeveledGameCoins
    (evaluateKey : ℕ → List Bool → List Bool × List Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (coins depth capacity keyCoins encCoins chooseCoins guessCoins : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (tape : List Bool) : Bool :=
  let target := evaluateKey n (tape.take (keyCoins n))
  let remaining := tape.drop (keyCoins n)
  let choiceBudget := modLeveledChooseCoinBudget (coins n) (depth n) (capacity n)
    (keyCoins n) (encCoins n) (chooseCoins n)
  let choice := modLeveledChooseCoins evaluateKey
    (fun input seed => zeroLinkChooseCoins evaluateKey evaluateEncrypt evaluateChoose input.1
      (depth input.1) (capacity input.1) (keyCoins input.1) (encCoins input.1) input.2 seed)
    n (coins n) (depth n) (capacity n) (keyCoins n) target.1 (remaining.take choiceBudget)
  let rest := remaining.drop choiceBudget
  let challenge := evaluateEncrypt (n, target.1,
    if bit then choice.msg₁ else choice.msg₀)
    (rest.take (encCoins n))
  modLeveledGuessCoins evaluateChoose evaluateEncrypt evaluateGuess n (capacity n)
    (encCoins n) (chooseCoins n) (guessCoins n) choice.state challenge (rest.drop (encCoins n))

/-- The actual modular choice law on the complete padded payload, including zero-link fallback.
The bounded component laws are the same as for the complete game; no replay law for the whole
choice procedure is assumed. -/
theorem eval_modLeveledAdversary_choose_eq_map_full_coins (E : Scheme)
    (adversary : Encryption.Adversary)
    (evaluateKey : ℕ → List Bool → List Bool × List Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (coins depth capacity keyCoins encCoins chooseCoins : ℕ → ℕ)
    (n pkBound : ℕ) {ctBound : ℕ}
    (hkey : ProbComp.eval (E.keyGen n) =
      (BitString.uniformList (keyCoins n)).map (evaluateKey n))
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
      key.1.length ≤ pkBound ∧ key.2.length ≤ capacity n)
    (hencrypt : ∀ pk, pk.length ≤ pkBound → ∀ message,
      ProbComp.eval (E.encrypt n pk message) =
        (BitString.uniformList (encCoins n)).map (evaluateEncrypt (n, pk, message)) ∧
      ∀ ciphertext ∈ (ProbComp.eval (E.encrypt n pk message)).support,
        ciphertext.length ≤ ctBound)
    (hchoose : ∀ artifact, (encPublicKey artifact).length ≤
        publicKeyLengthBound (depth n) (capacity n) pkBound ctBound →
      ProbComp.eval (adversary.choose n (encPublicKey artifact)) =
        (BitString.uniformList (chooseCoins n)).map (evaluateChoose (n, encPublicKey artifact)))
    (target : List Bool × List Bool)
    (htarget : target ∈ (ProbComp.eval (E.keyGen n)).support) :
    ProbComp.eval ((modLeveledAdversary E coins depth capacity adversary).choose n target.1) =
      (BitString.uniformList (modLeveledChooseCoinBudget (coins n) (depth n) (capacity n)
        (keyCoins n) (encCoins n) (chooseCoins n))).map
        (modLeveledChooseCoins evaluateKey
          (fun input seed => zeroLinkChooseCoins evaluateKey evaluateEncrypt evaluateChoose input.1
            (depth input.1) (capacity input.1) (keyCoins input.1) (encCoins input.1) input.2 seed)
          n (coins n) (depth n) (capacity n) (keyCoins n) target.1) := by
  apply eval_modLeveledAdversary_choose_eq_map_coins E adversary coins depth capacity
    evaluateKey _ n (keyCoins n)
      (depth n * keyCoins n + (depth n * capacity n * encCoins n + chooseCoins n)) target.1 hkey
  · intro _
    exact eval_zeroLinkAdversary_choose_eq_map_coins E adversary depth evaluateKey evaluateEncrypt
      evaluateChoose n (capacity n) pkBound (encCoins n) (keyCoins n) (chooseCoins n)
        target.1 (hkeys target htarget).1 hkey hkeys hencrypt
        hchoose
  · omega

/-- Component seed laws are restricted to bounded inputs. The target, saved choice and
challenge supports needed by the guessing law are obtained from the original game's binds;
none is assumed as an external replay premise. No security or correctness hypothesis is used. -/
theorem eval_game_modLeveledAdversary_eq_map_coins (E : Scheme)
    (adversary : Encryption.Adversary)
    (evaluateKey : ℕ → List Bool → List Bool × List Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (coins depth capacity keyCoins encCoins chooseCoins guessCoins : ℕ → ℕ)
    (bit : Bool) (n pkBound : ℕ) {ctBound stateBound : ℕ}
    (hkey : ProbComp.eval (E.keyGen n) =
      (BitString.uniformList (keyCoins n)).map (evaluateKey n))
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
      key.1.length ≤ pkBound ∧ key.2.length ≤ capacity n)
    (hencrypt : ∀ pk, pk.length ≤ pkBound → ∀ message,
      ProbComp.eval (E.encrypt n pk message) =
        (BitString.uniformList (encCoins n)).map (evaluateEncrypt (n, pk, message)) ∧
      ∀ ciphertext ∈ (ProbComp.eval (E.encrypt n pk message)).support,
        ciphertext.length ≤ ctBound)
    (hchoose : ∀ artifact, (encPublicKey artifact).length ≤
        publicKeyLengthBound (depth n) (capacity n) pkBound ctBound →
      ProbComp.eval (adversary.choose n (encPublicKey artifact)) =
        (BitString.uniformList (chooseCoins n)).map (evaluateChoose (n, encPublicKey artifact)) ∧
      ∀ chosen ∈ (ProbComp.eval (adversary.choose n (encPublicKey artifact))).support,
        chosen.state.length ≤ stateBound)
    (hguess : ∀ state ciphertext, state.length ≤ stateBound →
      ciphertext.length ≤ ctBound + 1 →
      ProbComp.eval (adversary.guess n state ciphertext) =
        (BitString.uniformList (guessCoins n)).map (evaluateGuess (n, state, ciphertext))) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (modLeveledAdversary E coins depth capacity adversary) bit n) =
      (BitString.uniformList (modLeveledGameCoinBudget (coins n) (depth n) (capacity n)
        (keyCoins n) (encCoins n) (chooseCoins n) (guessCoins n))).map
        (modLeveledGameCoins evaluateKey evaluateEncrypt evaluateChoose evaluateGuess coins depth
          capacity keyCoins encCoins chooseCoins guessCoins bit n) := by
  let choiceBudget := modLeveledChooseCoinBudget (coins n) (depth n) (capacity n)
    (keyCoins n) (encCoins n) (chooseCoins n)
  let guessBudget := leveledGuessCoinBudget (depth n) (capacity n) (encCoins n)
    (chooseCoins n) (guessCoins n)
  let evaluateZero := fun (input : ℕ × List Bool) seed =>
    zeroLinkChooseCoins evaluateKey evaluateEncrypt evaluateChoose input.1
      (depth input.1) (capacity input.1) (keyCoins input.1)
      (encCoins input.1) input.2 seed
  let chooseReplay := fun pk => modLeveledChooseCoins evaluateKey evaluateZero n (coins n)
    (depth n) (capacity n) (keyCoins n) pk
  let finish := fun (target : List Bool × List Bool) (chosen : Encryption.ChoiceOut Bool)
      encSeed guessSeed => modLeveledGuessCoins evaluateChoose evaluateEncrypt evaluateGuess
        n (capacity n) (encCoins n) (chooseCoins n) (guessCoins n) chosen.state
        (evaluateEncrypt (n, target.1, if bit then chosen.msg₁ else chosen.msg₀) encSeed) guessSeed
  have hchoiceReplay (target) (htarget : target ∈ (ProbComp.eval (E.keyGen n)).support) :
      ProbComp.eval ((modLeveledAdversary E coins depth capacity adversary).choose n target.1) =
        (BitString.uniformList choiceBudget).map (chooseReplay target.1) :=
    eval_modLeveledAdversary_choose_eq_map_full_coins E adversary evaluateKey evaluateEncrypt
      evaluateChoose coins depth capacity keyCoins encCoins chooseCoins n pkBound
      hkey hkeys hencrypt (fun artifact ha => (hchoose artifact ha).1) target htarget
  simp only [Encryption.game, Encryption.gameOn, ↓reduceIte, ProbComp.eval_bind]
  trans (ProbComp.eval (E.keyGen n)).bind fun target =>
    (BitString.uniformList choiceBudget).bind fun choiceSeed =>
      (BitString.uniformList (encCoins n)).bind fun encSeed =>
        (BitString.uniformList guessBudget).map
          (finish target (chooseReplay target.1 choiceSeed) encSeed)
  · refine PMF.bind_congr_on_support _ _ _ fun target htarget => ?_
    have hpk := (hkeys target htarget).1
    refine (PMF.bind_congr_on_support _ _ _ fun chosen hchosen =>
      PMF.bind_congr_on_support _ _ _ fun challenge hchallenge =>
        eval_modLeveledAdversary_guess_eq_map_coins E adversary coins depth capacity
          evaluateChoose evaluateEncrypt evaluateGuess n pkBound (encCoins n) (chooseCoins n)
          (guessCoins n) target chosen challenge hkeys htarget hchosen
          ((hencrypt target.1 hpk _).2 challenge hchallenge) hencrypt hchoose hguess).trans ?_
    simp only [hchoiceReplay target htarget, (hencrypt target.1 hpk _).1, PMF.bind_map]
    rfl
  rw [hkey, PMF.bind_map]
  dsimp only [Function.comp_def]
  trans (BitString.uniformList (keyCoins n)).bind fun keys =>
    (BitString.uniformList (choiceBudget + (encCoins n + guessBudget))).map fun rest =>
      finish (evaluateKey n keys) (chooseReplay (evaluateKey n keys).1 (rest.take choiceBudget))
        ((rest.drop choiceBudget).take (encCoins n))
        ((rest.drop choiceBudget).drop (encCoins n))
  · exact congrArg _ (funext fun _ => (BitString.uniformList_map_split3 _ _ _ _).symm)
  · exact (BitString.uniformList_map_split _ _ _).symm

/-- The complete replay is native polynomial time in the unary parameter and complete tape,
for either fixed challenge world. This does not assert a multiplicative runtime ratio to the
adversary's running time. -/
@[fun_prop] theorem computableInPolyTime_modLeveledGameCoins
    {evaluateKey : ℕ → List Bool → List Bool × List Bool}
    {evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
    {evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool}
    (hkey : ComputableInPolyTime (fun (n, tape) => evaluateKey n tape)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hencrypt : ComputableInPolyTime (fun (input, tape) => evaluateEncrypt input tape)
      encBitEncryptionSeed encBits)
    (hchoose : ComputableInPolyTime (fun (input, tape) => evaluateChoose input tape)
      encChooseCoinsInput (Encryption.encChoiceOut encBool))
    (hguess : ComputableInPolyTime (fun (input, tape) => evaluateGuess input tape)
      encGuessCoinsInput encBool)
    {coins depth capacity keyCoins encCoins chooseCoins guessCoins : ℕ → ℕ}
    (hcoins : ComputableInPolyTime coins encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary)
    (hkeyCoins : ComputableInPolyTime keyCoins encUnary encUnary)
    (hencCoins : ComputableInPolyTime encCoins encUnary encUnary)
    (hchooseCoins : ComputableInPolyTime chooseCoins encUnary encUnary)
    (hguessCoins : ComputableInPolyTime guessCoins encUnary encUnary) (bit : Bool) :
    ComputableInPolyTime (fun (n, tape) => modLeveledGameCoins evaluateKey evaluateEncrypt
      evaluateChoose evaluateGuess coins depth capacity keyCoins encCoins chooseCoins guessCoins
        bit n tape) (encProd encUnary encBits) encBool := by
  let evaluateZero := fun (input : ℕ × List Bool) seed => zeroLinkChooseCoins evaluateKey
    evaluateEncrypt evaluateChoose input.1 (depth input.1) (capacity input.1)
      (keyCoins input.1) (encCoins input.1) input.2 seed
  have hzero : ComputableInPolyTime (fun (input, seed) => evaluateZero input seed)
      encChooseCoinsInput (Encryption.encChoiceOut encBool) := by
    apply computableInPolyTime_zeroLinkChooseCoins hkey hencrypt hchoose <;> realize_ppt
  have _ : ComputableInPolyTime
      (fun n => modLeveledChooseCoinBudget (coins n) (depth n) (capacity n)
        (keyCoins n) (encCoins n) (chooseCoins n)) encUnary encUnary := by
    realize_ppt [modLeveledChooseCoinBudget]
  have _ := computableInPolyTime_modLeveledChooseCoins (input := encProd encUnary encBits)
    (evaluateZero := evaluateZero) hkey hzero (n := Prod.fst)
    (indexCoins := fun p : ℕ × List Bool => coins p.1)
    (depth := fun p => depth p.1) (capacity := fun p => capacity p.1)
    (keyCoins := fun p => keyCoins p.1)
    (challengePk := fun p => (evaluateKey p.1 (p.2.take (keyCoins p.1))).1)
    (tape := fun p => (p.2.drop (keyCoins p.1)).take (modLeveledChooseCoinBudget (coins p.1)
      (depth p.1) (capacity p.1) (keyCoins p.1) (encCoins p.1) (chooseCoins p.1)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)
  exact computableInPolyTime_modLeveledGuessCoins hchoose hencrypt hguess hchooseCoins hencCoins
    hguessCoins hcapacity (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-- Native strict-PPT components realize the complete existing modular reduction game from
the stated polynomial component allocations via `modLeveledGameCoins`, retaining the bounded
seeded-replay and output-length laws for `E.keyGen`, `E.encrypt`, `adversary.choose`, and
`adversary.guess`. Both challenge worlds share one evaluator family and budget. There is no
supplied key, saved-state or ciphertext support premise: the game itself supplies all three.
Fixed supported secret width and the depth convention `2 * budget` are inherited from the
canonical leveled overhead theorem. -/
theorem exists_modLeveledGame_coin_evaluator {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)
    {width coins budget capacity : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hcapacity_le : ∀ n, width n ≤ capacity n)
    (hcoins : ComputableInPolyTime coins encUnary encUnary)
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    let depth := fun n => 2 * budget n
    ∃ (keyCoins encCoins chooseCoins guessCoins : ℕ → ℕ)
      (evalKey : ℕ → List Bool → List Bool × List Bool)
      (evalEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (evalGuess : (ℕ × List Bool × List Bool) → List Bool → Bool),
      let evaluate := modLeveledGameCoins evalKey evalEncrypt evalChoose evalGuess coins
        depth capacity keyCoins encCoins chooseCoins guessCoins
      ComputableInPolyTime keyCoins encUnary encUnary ∧
      ComputableInPolyTime encCoins encUnary encUnary ∧
      ComputableInPolyTime chooseCoins encUnary encUnary ∧
      ComputableInPolyTime guessCoins encUnary encUnary ∧
      ComputableInPolyTime (fun (n, tape) => evalKey n tape)
        (encProd encUnary encBits) (encProd encBits encBits) ∧
      ComputableInPolyTime (fun (input, tape) => evalEncrypt input tape)
        encBitEncryptionSeed encBits ∧
      ComputableInPolyTime (fun (input, tape) => evalChoose input tape)
        encChooseCoinsInput (Encryption.encChoiceOut encBool) ∧
      ComputableInPolyTime (fun (input, tape) => evalGuess input tape)
        encGuessCoinsInput encBool ∧
      (∀ n, ProbComp.eval (E.keyGen n) =
        (BitString.uniformList (keyCoins n)).map (evalKey n)) ∧
      (∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support →
        keys.1.length ≤ keyCoins n ∧ keys.2.length ≤ capacity n) ∧
      (∀ n pk bit, pk.length ≤ keyCoins n →
        ProbComp.eval (E.encrypt n pk bit) =
          (BitString.uniformList (encCoins n)).map (evalEncrypt (n, pk, bit)) ∧
        ∀ ct ∈ (ProbComp.eval (E.encrypt n pk bit)).support, ct.length ≤ encCoins n) ∧
      (∀ n pk', pk'.length ≤ publicKeyLengthBound (depth n) (capacity n) (keyCoins n)
          (encCoins n) →
        ProbComp.eval (adversary.choose n pk') =
          (BitString.uniformList (chooseCoins n)).map (evalChoose (n, pk')) ∧
        ∀ choice ∈ (ProbComp.eval (adversary.choose n pk')).support,
          choice.state.length ≤ chooseCoins n) ∧
      (∀ n state ct', state.length ≤ chooseCoins n → ct'.length ≤ encCoins n + 1 →
        ProbComp.eval (adversary.guess n state ct') =
          (BitString.uniformList (guessCoins n)).map (evalGuess (n, state, ct'))) ∧
      (∀ bit, ComputableInPolyTime (fun (n, tape) => evaluate bit n tape)
        (encProd encUnary encBits) encBool) ∧
      PolynomiallyBounded (fun n => modLeveledGameCoinBudget (coins n) (depth n)
        (capacity n) (keyCoins n) (encCoins n) (chooseCoins n) (guessCoins n)) ∧
      ∀ bit n, ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (modLeveledAdversary E coins depth capacity adversary) bit n) =
        (BitString.uniformList (modLeveledGameCoinBudget (coins n) (depth n)
          (capacity n) (keyCoins n) (encCoins n) (chooseCoins n) (guessCoins n))).map
            (evaluate bit n) := by
  obtain ⟨c_kg, d_kg, c_enc, d_enc, c_ch, d_ch, c_gu, d_gu,
    evalKey, evalEncrypt, evalChoose, evalGuess, hevalKey, hevalEncrypt, hevalChoose, hevalGuess,
    hkey, hkeys, henc, _, hchoose, hguess, _, _, _, _⟩ :=
      exists_leveledAdversary_overhead hkeyGen hencrypt hadversary hwidth hcapacity_le
        hbudget hcapacity
  let keyCoins := fun n => c_kg * (n + 1) ^ d_kg
  let encCoins := fun n => c_enc * (2 * n + 2 * keyCoins n + 5) ^ d_enc
  let pubLen := fun n =>
    publicKeyLengthBound (2 * budget n) (capacity n) (keyCoins n) (encCoins n)
  let chooseCoins := fun n => c_ch * (2 * n + pubLen n + 2) ^ d_ch
  let guessCoins := fun n => c_gu * (2 * n + 2 * chooseCoins n + encCoins n + 4) ^ d_gu
  obtain ⟨hkeyCoins, hencCoins, hchooseCoins, hguessCoins⟩ :=
    computableInPolyTime_overheadBudgets hbudget hcapacity
      c_kg d_kg c_enc d_enc c_ch d_ch c_gu d_gu
  have hdepth : ComputableInPolyTime (fun n => 2 * budget n) encUnary encUnary :=
    (ComputableInPolyTime.const 2).unary_mul' hbudget
  have hconst3 : ComputableInPolyTime (fun _ : ℕ => 3) encUnary encUnary :=
    ComputableInPolyTime.const 3
  refine ⟨keyCoins, encCoins, chooseCoins, guessCoins, evalKey, evalEncrypt, evalChoose, evalGuess,
    hkeyCoins, hencCoins, hchooseCoins, hguessCoins,
    hevalKey, hevalEncrypt, hevalChoose, hevalGuess, hkey, hkeys, henc, hchoose, hguess,
    fun bit => computableInPolyTime_modLeveledGameCoins hevalKey hevalEncrypt hevalChoose hevalGuess
      hcoins hdepth hcapacity hkeyCoins hencCoins hchooseCoins hguessCoins bit,
    ComputableInPolyTime.polynomiallyBounded (hkeyCoins.unary_add'
      ((((hconst3.unary_mul' hcoins).unary_add'
        ((hdepth.unary_mul' hkeyCoins).unary_add'
          (((hdepth.unary_mul' hcapacity).unary_mul' hencCoins).unary_add'
            hchooseCoins)))).unary_add'
        (hencCoins.unary_add'
          ((((hdepth.unary_mul' hcapacity).unary_mul' hencCoins).unary_add'
            hchooseCoins).unary_add' hguessCoins)))),
    fun bit n => eval_game_modLeveledAdversary_eq_map_coins E adversary evalKey evalEncrypt
      evalChoose evalGuess coins (fun n => 2 * budget n) capacity keyCoins encCoins chooseCoins
      guessCoins bit n (keyCoins n) (hkey n) (hkeys n)
      (fun pk hpk message => henc n pk message hpk)
      (fun artifact hbound => hchoose n (encPublicKey artifact) hbound) (hguess n)⟩

/-! ### Supported intermediates on allocated tapes -/

/-- Exact allocation gives exact slice lengths, including zero budgets. This does not assert
supported replay behavior on shorter raw tapes. -/
theorem modLeveledGameCoins_slice_lengths
    (indexCoins depth capacity keyCoins encCoins chooseCoins guessCoins : ℕ)
    (tape : List Bool)
    (htape : tape.length = modLeveledGameCoinBudget indexCoins depth capacity keyCoins encCoins
      chooseCoins guessCoins) :
    let choiceBudget := modLeveledChooseCoinBudget indexCoins depth capacity keyCoins encCoins
      chooseCoins
    (tape.take keyCoins).length = keyCoins ∧
      ((tape.drop keyCoins).take choiceBudget).length = choiceBudget ∧
      (((tape.drop keyCoins).drop choiceBudget).take encCoins).length = encCoins ∧
      (((tape.drop keyCoins).drop choiceBudget).drop encCoins).length =
        leveledGuessCoinBudget depth capacity encCoins chooseCoins guessCoins := by
  dsimp only
  simp only [List.length_take, List.length_drop]
  unfold modLeveledGameCoinBudget at htape
  omega

/-- Every actual intermediate is supported on an exactly allocated tape. The component seed laws
only cover bounded keys/artifacts, and those bounds are derived from the preceding supports.
Both challenge bits use the same slices and preserve the original choice/challenge correlation. -/
theorem modLeveledGameCoins_intermediate_support (E : Scheme)
    (adversary : Encryption.Adversary)
    (evaluateKey : ℕ → List Bool → List Bool × List Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (coins depth capacity keyCoins encCoins chooseCoins guessCoins : ℕ → ℕ)
    (bit : Bool) (n pkBound : ℕ) {ctBound : ℕ}
    (hkey : ProbComp.eval (E.keyGen n) =
      (BitString.uniformList (keyCoins n)).map (evaluateKey n))
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
      key.1.length ≤ pkBound ∧ key.2.length ≤ capacity n)
    (hencrypt : ∀ pk, pk.length ≤ pkBound → ∀ message,
      ProbComp.eval (E.encrypt n pk message) =
        (BitString.uniformList (encCoins n)).map (evaluateEncrypt (n, pk, message)) ∧
      ∀ ciphertext ∈ (ProbComp.eval (E.encrypt n pk message)).support,
        ciphertext.length ≤ ctBound)
    (hchoose : ∀ artifact, (encPublicKey artifact).length ≤
        publicKeyLengthBound (depth n) (capacity n) pkBound ctBound →
      ProbComp.eval (adversary.choose n (encPublicKey artifact)) =
        (BitString.uniformList (chooseCoins n)).map (evaluateChoose (n, encPublicKey artifact)))
    (tape : List Bool)
    (htape : tape.length = modLeveledGameCoinBudget (coins n) (depth n) (capacity n)
      (keyCoins n) (encCoins n) (chooseCoins n) (guessCoins n)) :
    let target := evaluateKey n (tape.take (keyCoins n))
    let remaining := tape.drop (keyCoins n)
    let choiceBudget := modLeveledChooseCoinBudget (coins n) (depth n) (capacity n)
      (keyCoins n) (encCoins n) (chooseCoins n)
    let choice := modLeveledChooseCoins evaluateKey
      (fun input seed => zeroLinkChooseCoins evaluateKey evaluateEncrypt evaluateChoose input.1
        (depth input.1) (capacity input.1) (keyCoins input.1) (encCoins input.1) input.2 seed)
      n (coins n) (depth n) (capacity n) (keyCoins n) target.1 (remaining.take choiceBudget)
    let rest := remaining.drop choiceBudget
    let message := if bit then choice.msg₁ else choice.msg₀
    let challenge := evaluateEncrypt (n, target.1, message) (rest.take (encCoins n))
    target ∈ (ProbComp.eval (E.keyGen n)).support ∧
      choice ∈ (ProbComp.eval
        ((modLeveledAdversary E coins depth capacity adversary).choose n target.1)).support ∧
      challenge ∈ (ProbComp.eval (E.encrypt n target.1 message)).support := by
  dsimp only
  obtain ⟨hkeyLength, hchoiceLength, hencLength, _⟩ :=
    modLeveledGameCoins_slice_lengths (coins n) (depth n) (capacity n) (keyCoins n)
      (encCoins n) (chooseCoins n) (guessCoins n) tape htape
  have htarget : evaluateKey n (tape.take (keyCoins n)) ∈
      (ProbComp.eval (E.keyGen n)).support :=
    BitString.mem_support_of_uniformList_map hkey hkeyLength
  refine ⟨htarget,
    BitString.mem_support_of_uniformList_map
      (eval_modLeveledAdversary_choose_eq_map_full_coins E adversary evaluateKey evaluateEncrypt
        evaluateChoose coins depth capacity keyCoins encCoins chooseCoins n pkBound
        hkey hkeys hencrypt hchoose _ htarget) hchoiceLength,
    BitString.mem_support_of_uniformList_map (hencrypt _ (hkeys _ htarget).1 _).1 hencLength⟩

/-! ### Structured parameters and outer replay composition -/

/-- The parameters used by key generation, encrypted links and modular selectors. -/
structure ModLeveledPrimitiveParameters where
  /-- Security parameter supplied to the component algorithms. -/
  n : ℕ
  /-- Width of each of the three original modular selectors. -/
  indexCoins : ℕ
  /-- Number of links in the chain. -/
  depth : ℕ
  /-- Capacity reserved for each secret key. -/
  capacity : ℕ
  /-- Bits allocated to one key generation. -/
  keyCoins : ℕ
  /-- Bits allocated to one bit encryption. -/
  encCoins : ℕ

/-- Six unary fields in declaration order, each framed except the final encryption width. -/
enc_structure encModLeveledPrimitiveParameters : ModLeveledPrimitiveParameters where
  n : encUnary, indexCoins : encUnary, depth : encUnary, capacity : encUnary,
  keyCoins : encUnary, encCoins : encUnary

/-- A choice subcomputation after removing the adversary suffix. -/
structure ModLeveledChoiceJob where
  /-- Parameters read by the modular selector and the primitive algorithms. -/
  primitive : ModLeveledPrimitiveParameters
  /-- The base game's target public key. -/
  pk : List Bool
  /-- Primitive seed slice for this branch. -/
  seed : List Bool

/-- Framed primitive parameters and public key, followed by the raw seed slice. -/
enc_structure encModLeveledChoiceJob : ModLeveledChoiceJob where
  primitive : encModLeveledPrimitiveParameters, pk : encBits, seed : encBits

/-- Runtime metadata retained by the sampler. The preparer also computes the padded
choice length so the replay can cut the challenge and guessing suffix in a linear pass. -/
structure ModLeveledGameParameters where
  /-- Parameters passed to the primitive traversals. -/
  primitive : ModLeveledPrimitiveParameters
  /-- Bits allocated to the adversary's choice. -/
  chooseCoins : ℕ
  /-- Bits allocated to the adversary's guess. -/
  guessCoins : ℕ
  /-- Total padded choice block following the target key. -/
  choiceBudget : ℕ

/-- Framed primitive parameters and unary choice and guess widths, followed by the unary
padded choice length. -/
enc_structure encModLeveledGameParameters : ModLeveledGameParameters where
  primitive : encModLeveledPrimitiveParameters, chooseCoins : encUnary, guessCoins : encUnary,
  choiceBudget : encUnary

/-- Populate the game metadata from the component allocations. -/
@[expose] def ModLeveledGameParameters.prepare (p : ModLeveledPrimitiveParameters)
    (chooseCoins guessCoins : ℕ) : ModLeveledGameParameters :=
  ⟨p, chooseCoins, guessCoins,
    modLeveledChooseCoinBudget p.indexCoins p.depth p.capacity p.keyCoins p.encCoins chooseCoins⟩

/-- Framed game metadata followed by the complete raw game tape. -/
abbrev encModLeveledReplay := encProd encModLeveledGameParameters encBits

/-- External choice arguments, including the raw common payload. -/
structure ModLeveledGameParameters.ChoiceInput where
  /-- Prepared modular leveled game parameters. -/
  parameters : ModLeveledGameParameters
  /-- Public key of the target from the outer base game. -/
  targetKey : List Bool
  /-- Raw choice tape selected from the complete game input. -/
  tape : List Bool

/-- Right-nested encoding of framed game metadata, target public key, and raw choice tape. -/
enc_structure encModLeveledChoiceReplay : ModLeveledGameParameters.ChoiceInput where
  parameters : encModLeveledGameParameters, targetKey : encBits, tape : encBits

/-- Raw input of the original tagged guessing stage. -/
structure ModLeveledGuessInput where
  /-- Prepared modular leveled game parameters. -/
  parameters : ModLeveledGameParameters
  /-- Tagged saved state returned by the choice stage. -/
  state : List Bool
  /-- Challenge ciphertext supplied to the guessing stage. -/
  challenge : List Bool
  /-- Raw guessing tape suffix. -/
  tape : List Bool

/-- Right-nested encoding of framed metadata, tagged state, challenge, and raw guessing tape. -/
enc_structure encModLeveledGuessReplay : ModLeveledGuessInput where
  parameters : encModLeveledGameParameters, state : encBits, challenge : encBits, tape : encBits

/-- Replay the padded choice using the original zero-link payload and modular selector. -/
@[expose] def ModLeveledGameParameters.choose
    (p : ModLeveledGameParameters) (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (pk tape : List Bool) : Encryption.ChoiceOut Bool :=
  let m := p.primitive
  modLeveledChooseCoins evalK (fun input seed =>
    zeroLinkChooseCoins evalK evalE evalCh input.1 m.depth m.capacity m.keyCoins m.encCoins
      input.2 seed) m.n m.indexCoins m.depth m.capacity m.keyCoins pk tape

/-- Replay the original tagged guess with the prepared component allocations. -/
@[expose] def ModLeveledGameParameters.guess
    (p : ModLeveledGameParameters)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (state challenge tape : List Bool) : Bool :=
  modLeveledGuessCoins evalCh evalE evalGu p.primitive.n p.primitive.capacity
    p.primitive.encCoins p.chooseCoins p.guessCoins state challenge tape

/-- Native game replay on prepared metadata. All four seed blocks use the original layout. -/
@[expose] def ModLeveledGameParameters.replay
    (p : ModLeveledGameParameters) (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool) (world : Bool)
    (tape : List Bool) : Bool :=
  let n := p.primitive.n
  let target := evalK n (tape.take p.primitive.keyCoins)
  let rem := tape.drop p.primitive.keyCoins
  let choice := p.choose evalK evalE evalCh target.1 (rem.take p.choiceBudget)
  let rest := rem.drop p.choiceBudget
  let message := if world then choice.msg₁ else choice.msg₀
  let challenge := evalE (n, target.1, message) (rest.take p.primitive.encCoins)
  p.guess evalCh evalE evalGu choice.state challenge (rest.drop p.primitive.encCoins)

/-- Preparing the values for the current security parameter reproduces the exact original
evaluator in either world, even on a short raw tape. -/
theorem ModLeveledGameParameters.replay_prepare
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (i D C qK qE qCh qGu : ℕ → ℕ) (world : Bool) (n : ℕ) (tape : List Bool) :
    (ModLeveledGameParameters.prepare ⟨n, i n, D n, C n, qK n, qE n⟩ (qCh n) (qGu n)).replay
      evalK evalE evalCh evalGu world tape =
    modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world n tape := by
  rfl

/-- The outer game uses the native clocks at the correlated raw inputs to all four stages.
The two tagged stage certificates supply the costs of the original modular choice and guess. -/
theorem ModLeveledGameParameters.computableInO_replay
    {evalK : ℕ → List Bool → List Bool × List Bool}
    {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
    {evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool}
    {TK SK : ℕ × List Bool → ℕ} {TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ}
    {TC SC : ModLeveledGameParameters.ChoiceInput → ℕ}
    {TG SG : ModLeveledGuessInput → ℕ}
    (hk : ComputableInOWithOutput (fun p => evalK p.1 p.2) (encProd encUnary encBits)
      (encProd encBits encBits) TK SK)
    (he : ComputableInOWithOutput (fun p => evalE p.1 p.2) encBitEncryptionSeed encBits TE SE)
    (hc : ComputableInOWithOutput (fun x : ModLeveledGameParameters.ChoiceInput =>
        x.parameters.choose evalK evalE evalCh x.targetKey x.tape)
      encModLeveledChoiceReplay (Encryption.encChoiceOut encBool) TC SC)
    (hg : ComputableInOWithOutput (fun x : ModLeveledGuessInput =>
        x.parameters.guess evalCh evalE evalGu x.state x.challenge x.tape)
      encModLeveledGuessReplay encBool TG SG) (world : Bool) :
    let keyArg := fun p : ModLeveledGameParameters × List Bool =>
      (p.1.primitive.n, p.2.take p.1.primitive.keyCoins)
    let target := fun p => evalK (keyArg p).1 (keyArg p).2
    let rem := fun p : ModLeveledGameParameters × List Bool => p.2.drop p.1.primitive.keyCoins
    let choiceArg : ModLeveledGameParameters × List Bool → ModLeveledGameParameters.ChoiceInput :=
      fun p => ⟨p.1, (target p).1, (rem p).take p.1.choiceBudget⟩
    let chosen := fun p : ModLeveledGameParameters × List Bool =>
      p.1.choose evalK evalE evalCh (target p).1 ((rem p).take p.1.choiceBudget)
    let rest := fun p => (rem p).drop p.1.choiceBudget
    let encArg := fun p => ((p.1.primitive.n, (target p).1,
      if world then (chosen p).msg₁ else (chosen p).msg₀),
      (rest p).take p.1.primitive.encCoins)
    let challenge := fun p => evalE (encArg p).1 (encArg p).2
    let guessArg : ModLeveledGameParameters × List Bool → ModLeveledGuessInput :=
      fun p => ⟨p.1, (chosen p).state, challenge p, (rest p).drop p.1.primitive.encCoins⟩
    ComputableInOWithOutput
      (fun p => p.1.replay evalK evalE evalCh evalGu world p.2) encModLeveledReplay
      encBool (fun p => (encModLeveledReplay p).length +
        TK (keyArg p) + TC (choiceArg p) + TE (encArg p) + TG (guessArg p))
      (fun p => (encModLeveledReplay p).length +
        SK (keyArg p) + SC (choiceArg p) + SE (encArg p) + SG (guessArg p)) := by
  have hm := ComputableInOWithOutput.fst encModLeveledGameParameters encBits
  have ht := ComputableInOWithOutput.snd encModLeveledGameParameters encBits
  have hp := encModLeveledGameParameters_primitive_inO.comp_linear hm
  have hn := encModLeveledPrimitiveParameters_n_inO.comp_linear hp
  have hqk := encModLeveledPrimitiveParameters_keyCoins_inO.comp_linear hp
  have hqe := encModLeveledPrimitiveParameters_encCoins_inO.comp_linear hp
  have hqc := encModLeveledGameParameters_choiceBudget_inO.comp_linear hm
  have htake := ComputableInOWithOutput.of_linear ComputableInDegree.bitsTake
  have hdrop := ComputableInOWithOutput.of_linear ComputableInDegree.bitsDrop
  have hkey := hk.comp (hn.prod (htake.comp_linear (ht.prod hqk)))
  have hrem := hdrop.comp_linear (ht.prod hqk)
  have hchoice := hc.comp (encModLeveledChoiceReplay_mk_inO hm hkey.fst'
    (htake.comp_linear (hrem.prod hqc)))
  have hrest := hdrop.comp_linear (hrem.prod hqc)
  have hmsgProd := (ComputableInOWithOutput.of_eq (encIn := encMessagePair encBool)
    (encMid := encProd encBool encBool) (f := fun m : MessagePair Bool => (m.msg₀, m.msg₁))
    (fun _ => rfl)).comp_linear (Encryption.encChoiceOut_toMessagePair_inO encBool)
  have hmsg := (match world with
    | false => hmsgProd.fst'
    | true => hmsgProd.snd' : ComputableInOWithOutput (fun c : Encryption.ChoiceOut Bool =>
      if world then c.msg₁ else c.msg₀) (Encryption.encChoiceOut encBool) encBool
      (fun c => (Encryption.encChoiceOut encBool c).length)
      (fun c => (Encryption.encChoiceOut encBool c).length)).comp_linear hchoice
  have hchallenge := he.comp ((hn.prod (hkey.fst'.prod hmsg)).prod
    (htake.comp_linear (hrest.prod hqe)))
  have hguess := hg.comp (encModLeveledGuessReplay_mk_inO hm
    ((Encryption.encChoiceOut_state_inO encBool).comp_linear hchoice)
    hchallenge (hdrop.comp_linear (hrest.prod hqe)))
  apply hguess.mono 32 <;> intro p <;> dsimp only [Function.comp_apply, encModLeveledReplay] <;>
    omega

/-! ### Paid native sampling machines and allocated tapes -/

/-- Framed game metadata followed by one unary bit for each allocated coin. -/
abbrev encModLeveledSamplerInput := encProd encModLeveledGameParameters encUnary

/-- The preparer's output pairs the original modular game's metadata with its full unary coin
allocation. The metadata includes the padded choice length needed to locate the challenge. -/
@[expose] def ModLeveledGameParameters.sampleInput
    (i D C qK qE qCh qGu : ℕ → ℕ) (n : ℕ) : ModLeveledGameParameters × ℕ :=
  (prepare ⟨n, i n, D n, C n, qK n, qE n⟩ (qCh n) (qGu n),
    modLeveledGameCoinBudget (i n) (D n) (C n) (qK n) (qE n) (qCh n) (qGu n))

/-- Prepare the metadata and full unary tape allocation from the component widths. -/
@[fun_prop] theorem ModLeveledGameParameters.computableInPolyTime_sampleInput
    {i D C qK qE qCh qGu : ℕ → ℕ}
    (hi : ComputableInPolyTime i encUnary encUnary) (hD : ComputableInPolyTime D encUnary encUnary)
    (hC : ComputableInPolyTime C encUnary encUnary) (hK : ComputableInPolyTime qK encUnary encUnary)
    (hE : ComputableInPolyTime qE encUnary encUnary)
    (hCh : ComputableInPolyTime qCh encUnary encUnary)
    (hGu : ComputableInPolyTime qGu encUnary encUnary) :
    ComputableInPolyTime (sampleInput i D C qK qE qCh qGu) encUnary
      encModLeveledSamplerInput := by
  realize_ppt [sampleInput, prepare, modLeveledGameCoinBudget, modLeveledChooseCoinBudget,
    leveledGuessCoinBudget]

/-- The input to a modular game replay sampled with the parameter's exact coin budget. -/
structure ModLeveledAllocatedTape (i D C qK qE qCh qGu : ℕ → ℕ) where
  /-- Security parameter of the prepared game. -/
  n : ℕ
  /-- Raw tape delivered by the fair-coin sampler. -/
  tape : List Bool
  /-- Every sample has the full allocated length. -/
  length_eq : tape.length = (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).2

/-- Forget the length certificate to obtain exactly the metadata and raw tape expected by
the original deterministic replay. -/
@[expose] def ModLeveledAllocatedTape.toReplay {i D C qK qE qCh qGu : ℕ → ℕ} :
    ModLeveledAllocatedTape i D C qK qE qCh qGu ↪ ModLeveledGameParameters × List Bool :=
  ⟨fun a => ((ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu a.n).1, a.tape), by
    rintro ⟨n, w, hw⟩ ⟨n', w', hw'⟩ h
    obtain rfl : n = n' :=
      congrArg (fun p : ModLeveledGameParameters × List Bool => p.1.primitive.n) h
    obtain rfl : w = w' := congrArg Prod.snd h
    rfl⟩

/-- The sampler's framed metadata followed by the unmodified coin bits. The security parameter
is recoverable from the primitive parameters in the frame. -/
@[expose] def encModLeveledAllocatedTape (i D C qK qE qCh qGu : ℕ → ℕ) :
    ModLeveledAllocatedTape i D C qK qE qCh qGu ↪ List Bool :=
  ModLeveledAllocatedTape.toReplay.trans encModLeveledReplay

section Replay

variable {E : Scheme} {adversary : Encryption.Adversary}
  {evalK : ℕ → List Bool → List Bool × List Bool}
  {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
  {evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
  {evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool}
  {i D C qK qE qCh qGu : ℕ → ℕ}

/-- Execution of the original game with its actual prepared replay on allocated tapes. Native
time includes the preparer, both handoffs, one pass of the sampler and the replay. Space
bounds all prefixes of the composed machine. The bounded component laws imply the exact game
distribution and cover correlated choices and challenges in either world. -/
theorem modLeveledGameMachine_spec {kp kr : ℕ} {P R : Type}
    (preparer : MultiTapeTM kp Bool P) (replay : MultiTapeTM kr Bool R) (world : Bool)
    {n pkBound ctBound stateBound tp sp tr sr : ℕ}
    (hp : preparer.ComputesInTimeAndSpace (encUnary n)
      (encModLeveledSamplerInput
        (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n)) tp sp)
    (hr : let data := ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n
      ∀ tape : List Bool, tape.length = data.2 →
        replay.ComputesInTimeAndSpace (encModLeveledReplay (data.1, tape))
          (encBool (data.1.replay evalK evalE evalCh evalGu world tape)) tr sr)
    (hkey : ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n))
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
      key.1.length ≤ pkBound ∧ key.2.length ≤ C n)
    (hencrypt : ∀ pk, pk.length ≤ pkBound → ∀ message,
      ProbComp.eval (E.encrypt n pk message) =
        (BitString.uniformList (qE n)).map (evalE (n, pk, message)) ∧
      ∀ ciphertext ∈ (ProbComp.eval (E.encrypt n pk message)).support, ciphertext.length ≤ ctBound)
    (hchoose : ∀ artifact, (encPublicKey artifact).length ≤
        publicKeyLengthBound (D n) (C n) pkBound ctBound →
      ProbComp.eval (adversary.choose n (encPublicKey artifact)) =
        (BitString.uniformList (qCh n)).map (evalCh (n, encPublicKey artifact)) ∧
      ∀ chosen ∈ (ProbComp.eval (adversary.choose n (encPublicKey artifact))).support,
        chosen.state.length ≤ stateBound)
    (hguess : ∀ state ciphertext, state.length ≤ stateBound → ciphertext.length ≤ ctBound + 1 →
      ProbComp.eval (adversary.guess n state ciphertext) =
        (BitString.uniformList (qGu n)).map (evalGu (n, state, ciphertext))) :
    let data := ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n
    let width := (delimit (encModLeveledGameParameters data.1)).length + data.2
    let time := 2 * tp + 4 + 2 * (width + 1) + 4 + tr
    let replaySpace := (kr + 2) * (2 * max sr (width + 2) + 1)
    let machine := sampleAndReplay preparer replay
    (∀ final ∈ (ProbComp.eval
      (machine.runClosedConfigFrom time (machine.initialConfig (encUnary n)))).support,
      final.tapes.state = none) ∧
    ProbComp.eval (machine.runClosed time (encUnary n)) =
      (ProbComp.eval (Encryption.game E.keyGen E.encrypt
        (modLeveledAdversary E i D C adversary) world n)).map encBool ∧
    machine.toNTM.RunsInSpace (encUnary n)
      ((kr + 2 + kp + 2) * (2 * max (max sp replaySpace) (width + 2) + 1)) := by
  let data := ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n
  have h := comp_pairSampler_of_computesInTimeAndSpace preparer replay
    (y := encModLeveledGameParameters data.1) (budget := data.2)
    (f := fun w => encBool (data.1.replay evalK evalE evalCh evalGu world w)) hp hr
  refine ⟨h.1, ?_, h.2.2⟩
  rw [eval_game_modLeveledAdversary_eq_map_coins E adversary evalK evalE evalCh evalGu
    i D C qK qE qCh qGu world n pkBound hkey hkeys hencrypt hchoose hguess, PMF.map_comp]
  exact h.2.1.trans (congrArg (fun g => (BitString.uniformList data.2).map g)
    (funext fun w => congrArg encBool (ModLeveledGameParameters.replay_prepare
      evalK evalE evalCh evalGu i D C qK qE qCh qGu world n w)))

/-- A replay certificate on exactly allocated inputs supplies one finite replay table for every
security parameter. The native machine pays the preparer's actual clocks, both buffered
handoffs and the replay time and workspace at that parameter. The component laws identify its
output distribution with the original encryption game in the chosen world. -/
theorem exists_modLeveledGameMachine_of_allocated {kp : ℕ} {P : Type}
    (preparer : MultiTapeTM kp Bool P) (world : Bool) {T S : ℕ → ℕ}
    (hr : ComputableInOWithOutput (fun a : ModLeveledAllocatedTape i D C qK qE qCh qGu =>
        modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world a.n a.tape)
      (encModLeveledAllocatedTape i D C qK qE qCh qGu) encBool (fun a => T a.n) (fun a => S a.n)) :
    ∃ (c kr : ℕ) (R : Type) (_ : Finite R) (replay : MultiTapeTM kr Bool R),
      ∀ (n pkBound tp sp : ℕ) {ctBound stateBound : ℕ},
      preparer.ComputesInTimeAndSpace (encUnary n)
        (encModLeveledSamplerInput (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n))
        tp sp →
      ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n) →
      (∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
        key.1.length ≤ pkBound ∧ key.2.length ≤ C n) →
      (∀ pk, pk.length ≤ pkBound → ∀ message,
        ProbComp.eval (E.encrypt n pk message) =
          (BitString.uniformList (qE n)).map (evalE (n, pk, message)) ∧
        ∀ ciphertext ∈ (ProbComp.eval (E.encrypt n pk message)).support,
          ciphertext.length ≤ ctBound) →
      (∀ artifact, (encPublicKey artifact).length ≤
          publicKeyLengthBound (D n) (C n) pkBound ctBound →
        ProbComp.eval (adversary.choose n (encPublicKey artifact)) =
          (BitString.uniformList (qCh n)).map (evalCh (n, encPublicKey artifact)) ∧
        ∀ chosen ∈ (ProbComp.eval (adversary.choose n (encPublicKey artifact))).support,
          chosen.state.length ≤ stateBound) →
      (∀ state ciphertext, state.length ≤ stateBound → ciphertext.length ≤ ctBound + 1 →
        ProbComp.eval (adversary.guess n state ciphertext) =
          (BitString.uniformList (qGu n)).map (evalGu (n, state, ciphertext))) →
      let data := ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n
      let width := (delimit (encModLeveledGameParameters data.1)).length + data.2
      let time := 2 * tp + 4 + 2 * (width + 1) + 4 + c * (T n + 1)
      let replaySpace := (kr + 2) * (2 * max (c * (S n + 1)) (width + 2) + 1)
      let machine := sampleAndReplay preparer replay
      (∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom time (machine.initialConfig (encUnary n)))).support,
        final.tapes.state = none) ∧
      ProbComp.eval (machine.runClosed time (encUnary n)) =
        (ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (modLeveledAdversary E i D C adversary) world n)).map encBool ∧
      machine.toNTM.RunsInSpace (encUnary n)
        ((kr + 2 + kp + 2) * (2 * max (max sp replaySpace) (width + 2) + 1)) := by
  obtain ⟨c, ⟨kr, R, hR, replay, hrun⟩, _⟩ := hr
  refine ⟨c, kr, R, hR, replay, ?_⟩
  intro n pkBound tp sp ctBound stateBound hp hkey hkeys hencrypt hchoose hguess
  apply modLeveledGameMachine_spec preparer replay world hp _ hkey hkeys hencrypt hchoose hguess
  dsimp only
  intro tape hlength
  simpa only [encModLeveledAllocatedTape, Function.Embedding.trans_apply,
    ModLeveledAllocatedTape.toReplay, Function.Embedding.coeFn_mk,
    ModLeveledGameParameters.sampleInput, ModLeveledGameParameters.replay_prepare] using
    hrun ⟨n, tape, hlength⟩

end Replay

/-- Native strict-PPT scheme and adversary components give actual finite preparer and replay
tables for each world of the original modular game, retaining the bounded component replay and
length laws and certifying that `replay` computes `ModLeveledGameParameters.replay` on every
allocated tape. Preparation uses its own polynomial time and space bounds on the unary security
parameter; replay uses separate bounds on the full sampled input length. This realization uses
total polynomial-time replay, including recomputing its allocation functions, in its charged
replay clock. -/
theorem exists_modLeveledGameMachine {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)
    {width coins budget capacity : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hcapacity_le : ∀ n, width n ≤ capacity n)
    (hcoins : ComputableInPolyTime coins encUnary encUnary)
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    let depth := fun n => 2 * budget n
    ∃ (qK qE qCh qGu : ℕ → ℕ)
      (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
      (kp : ℕ) (P : Type) (_ : Finite P) (preparer : MultiTapeTM kp Bool P) (tp sp : ℕ → ℕ),
      ComputableInPolyTime qK encUnary encUnary ∧
      ComputableInPolyTime qE encUnary encUnary ∧
      ComputableInPolyTime qCh encUnary encUnary ∧
      ComputableInPolyTime qGu encUnary encUnary ∧
      ComputableInPolyTime (fun (n, tape) => evalK n tape)
        (encProd encUnary encBits) (encProd encBits encBits) ∧
      ComputableInPolyTime (fun (input, tape) => evalE input tape)
        encBitEncryptionSeed encBits ∧
      ComputableInPolyTime (fun (input, tape) => evalCh input tape)
        encChooseCoinsInput (Encryption.encChoiceOut encBool) ∧
      ComputableInPolyTime (fun (input, tape) => evalGu input tape)
        encGuessCoinsInput encBool ∧
      (∀ n, ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n)) ∧
      (∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support →
        keys.1.length ≤ qK n ∧ keys.2.length ≤ capacity n) ∧
      (∀ n pk bit, pk.length ≤ qK n →
        ProbComp.eval (E.encrypt n pk bit) =
          (BitString.uniformList (qE n)).map (evalE (n, pk, bit)) ∧
        ∀ ct ∈ (ProbComp.eval (E.encrypt n pk bit)).support, ct.length ≤ qE n) ∧
      (∀ n pk', pk'.length ≤ publicKeyLengthBound (depth n) (capacity n) (qK n) (qE n) →
        ProbComp.eval (adversary.choose n pk') =
          (BitString.uniformList (qCh n)).map (evalCh (n, pk')) ∧
        ∀ choice ∈ (ProbComp.eval (adversary.choose n pk')).support,
          choice.state.length ≤ qCh n) ∧
      (∀ n state ct', state.length ≤ qCh n → ct'.length ≤ qE n + 1 →
        ProbComp.eval (adversary.guess n state ct') =
          (BitString.uniformList (qGu n)).map (evalGu (n, state, ct'))) ∧
      PolynomiallyBounded tp ∧ PolynomiallyBounded sp ∧
      PolynomiallyBounded (fun n => modLeveledGameCoinBudget (coins n) (depth n) (capacity n)
        (qK n) (qE n) (qCh n) (qGu n)) ∧ ∀ world,
      ∃ (kr : ℕ) (R : Type) (_ : Finite R) (replay : MultiTapeTM kr Bool R) (tr sr : ℕ → ℕ),
      PolynomiallyBounded tr ∧ PolynomiallyBounded sr ∧ ∀ n,
      let data := ModLeveledGameParameters.sampleInput coins depth capacity qK qE qCh qGu n
      let W := (delimit (encModLeveledGameParameters data.1)).length + data.2
      let time := 2 * tp n + 4 + 2 * (W + 1) + 4 + tr W
      let replaySpace := (kr + 2) * (2 * max (sr W) (W + 2) + 1)
      let machine := sampleAndReplay preparer replay
      preparer.ComputesInTimeAndSpace (encUnary n)
        (encModLeveledSamplerInput data) (tp n) (sp n) ∧
      (∀ tape : List Bool, tape.length = data.2 →
        replay.ComputesInTimeAndSpace (encModLeveledReplay (data.1, tape))
          (encBool (data.1.replay evalK evalE evalCh evalGu world tape)) (tr W) (sr W)) ∧
      (∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom time (machine.initialConfig (encUnary n)))).support,
        final.tapes.state = none) ∧
      ProbComp.eval (machine.runClosed time (encUnary n)) =
        (ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (modLeveledAdversary E coins depth capacity adversary) world n)).map encBool ∧
      machine.toNTM.RunsInSpace (encUnary n)
        ((kr + 2 + kp + 2) * (2 * max (max (sp n) replaySpace) (W + 2) + 1)) := by
  let depth := fun n => 2 * budget n
  obtain ⟨qK, qE, qCh, qGu, evalK, evalE, evalCh, evalGu, hK, hE, hCh, hGu,
    hevalK, hevalE, hevalCh, hevalGu, hkey, hkeys, henc, hchoose, hguess, heval, hbudgetPoly, _⟩ :=
    exists_modLeveledGame_coin_evaluator hkeyGen hencrypt hadversary hwidth hcapacity_le
      hcoins hbudget hcapacity
  let eval := modLeveledGameCoins evalK evalE evalCh evalGu coins depth capacity qK qE qCh qGu
  let data := ModLeveledGameParameters.sampleInput coins depth capacity qK qE qCh qGu
  have hdepth : ComputableInPolyTime depth encUnary encUnary := by realize_ppt [depth]
  obtain ⟨tp, sp, htp, hsp, kp, P, hP, preparer, hp⟩ :=
    ModLeveledGameParameters.computableInPolyTime_sampleInput hcoins
      hdepth hcapacity hK hE hCh hGu
  refine ⟨qK, qE, qCh, qGu, evalK, evalE, evalCh, evalGu, kp, P, hP, preparer, tp, sp,
    hK, hE, hCh, hGu, hevalK, hevalE, hevalCh, hevalGu, hkey, hkeys, henc, hchoose, hguess,
    htp, hsp, hbudgetPoly, fun world => ?_⟩
  obtain ⟨tr, sr, htr, hsr, kr, R, hR, replay, hr⟩ :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : ModLeveledGameParameters × List Bool => eval world p.1.primitive.n p.2)
      encModLeveledReplay encBool)
  refine ⟨kr, R, hR, replay, tr, sr, htr, hsr, fun n => ?_⟩
  let W := (delimit (encModLeveledGameParameters (data n).1)).length + (data n).2
  have hprep : preparer.ComputesInTimeAndSpace (encUnary n)
      (encModLeveledSamplerInput (data n)) (tp n) (sp n) := by
    simpa only [encUnary_apply, List.length_replicate] using hp n
  have hreplay (w : List Bool) (hw : w.length = (data n).2) :
      replay.ComputesInTimeAndSpace (encModLeveledReplay ((data n).1, w))
        (encBool ((data n).1.replay evalK evalE evalCh evalGu world w)) (tr W) (sr W) := by
    have hlength : (encModLeveledReplay ((data n).1, w)).length = W := by
      change (delimit (encModLeveledGameParameters (data n).1) ++ w).length = _
      rw [List.length_append, hw]
    rw [← hlength]
    exact hr ((data n).1, w)
  have hspec := modLeveledGameMachine_spec preparer replay world hprep hreplay
    (hkey n) (hkeys n) (fun pk hpk msg => henc n pk msg hpk)
    (fun art hlen => hchoose n (encPublicKey art) hlen) (hguess n)
  exact ⟨hprep, hreplay, hspec.1, hspec.2.1, hspec.2.2⟩

end Cslib.Crypto.Homomorphic.Leveled
