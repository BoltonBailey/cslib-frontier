/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.ExactSecurity
public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.CoinTape
public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Reduction.CoinTape
public import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.CoinTape.Bounds
import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Size
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Saved coin tapes for modular leveled link, zero-link and guessing stages

This module defines deterministic coin-tape evaluators and exact uniform-tape replay laws for the
individual stages of the modular leveled IND-CPA reduction:

* `Scheme.chooseLinkAtCoins` and `Scheme.chooseModLinkCoins`: choice stage for encrypted-link
  hybrids, preserving the exact modular index distribution.
* `Leveled.zeroLinkChooseCoins`: choice stage for the zero-link branch, including depth zero.
* `Leveled.publicKeyGameCoins` and `Scheme.eval_modLinkAdversary_guess_eq_map_coins`: adaptive
  public-key game and guessing-stage replay on supported modular choices.
* `Scheme.exists_modLinkAdversary_choose_coin_evaluator` and
  `Scheme.exists_modLinkAdversary_guess_coin_evaluator`: native polynomial-time replay and
  polynomial composite coin budgets derived directly from strict-PPT components.

These are execution-level coin-realization results for individual stages; they do not assert the
multiplicative Turing-machine runtime ratio of [Gentry2009, Section 2, Theorem 4].

## Main definitions

* `Cslib.Crypto.Homomorphic.Leveled.encBitEncryptionSeed`: seeded bit-encryption evaluator input.
* `Cslib.Crypto.Homomorphic.Leveled.encGuessCoinsInput`: seeded guessing evaluator input.
* `Cslib.Crypto.Homomorphic.Scheme.chooseLinkAtCoins`: replay known-key generation and choice.
* `Cslib.Crypto.Homomorphic.Scheme.chooseModLinkCoins`: replay modular selection and choice.
* `Cslib.Crypto.Homomorphic.Leveled.zeroLinkChooseCoins`: replay the original zero-link choice.
* `Cslib.Crypto.Homomorphic.Leveled.publicKeyGameCoins`: replay the adaptive public-key game.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.eval_modLinkAdversary_choose_eq_map_coins`: exact modular
  choice law.
* `Cslib.Crypto.Homomorphic.Leveled.eval_zeroLinkAdversary_choose_eq_map_coins`: exact zero-link
  choice replay from supported-input component laws.
* `Cslib.Crypto.Homomorphic.Leveled.eval_publicKeyGame_eq_map_coins`: exact adaptive-game replay.
* `Cslib.Crypto.Homomorphic.Scheme.eval_modLinkAdversary_guess_eq_map_coins_of_bounds`: actual
  modular guessing replay from bounded component inputs.
* `Cslib.Crypto.Homomorphic.Scheme.exists_modLinkAdversary_choose_coin_evaluator` and
  `Cslib.Crypto.Homomorphic.Scheme.exists_modLinkAdversary_guess_coin_evaluator`: native replay
  and polynomial composite budgets from strict-PPT components.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*][Gentry2009]
-/

public section

open Cslib.Probability Turing.MultiTapeTM
open scoped Cslib.Crypto.Encryption

namespace Cslib.Crypto.Homomorphic.Leveled

/-- Native bit-encryption evaluator input `((1ⁿ, pk, bit), seed)`: the unary security parameter
`n`, public-key word `pk`, and plaintext bit `bit` are framed as `encKeyedInput encBool` before
the raw encryption seed `seed`, with no tag bits. -/
abbrev encBitEncryptionSeed : (ℕ × List Bool × Bool) × List Bool ↪ List Bool :=
  encProd (encKeyedInput encBool) encBits

/-- Seeded guessing evaluator input `((1ⁿ, state, ct), tape)`: the unary security parameter `n`,
saved state `state`, and challenge ciphertext `ct` are framed as `Encryption.encGuessInput` before
the raw coin tape `tape`, with no tag bits. -/
abbrev encGuessCoinsInput : (ℕ × List Bool × List Bool) × List Bool ↪ List Bool :=
  encProd Encryption.encGuessInput encBits

/-- A valid splice exposes the original number of public keys and links. The supplied challenge
and every supported component ciphertext must obey the same ciphertext bound. -/
theorem length_encPublicKey_support_splice_le {E : Scheme}
    {n capacity pkBound ctBound cut : ℕ} {before after : List (List Bool × List Bool)}
    {predecessor next : List Bool × List Bool} {challenge : List Bool}
    {links : List (List (List Bool))}
    (hcut : cut < predecessor.2.length)
    (hkeys : ∀ key ∈ before ++ predecessor :: next :: after,
      key.1.length ≤ pkBound ∧ key.2.length ≤ capacity)
    (hencrypt : ∀ key ∈ before ++ predecessor :: next :: after, ∀ bit ct,
      ct ∈ (ProbComp.eval (E.encrypt n key.1 bit)).support → ct.length ≤ ctBound)
    (hchallenge : challenge.length ≤ ctBound)
    (hlinks : links ∈ (ProbComp.eval
      (E.spliceEncryptedKeyLink n before predecessor next after cut challenge)).support) :
    (encPublicKey ((before ++ predecessor :: next :: after).map Prod.fst, links)).length ≤
      publicKeyLengthBound (before.length + after.length + 1) capacity pkBound ctBound := by
  have htable := Scheme.length_and_mem_of_mem_support_spliceEncryptedKeyLink hcut
    (fun key hkey => ⟨(hkeys key hkey).2, hencrypt key hkey⟩) hchallenge hlinks
  apply length_encPublicKey_le
  · simp only [List.length_map, List.length_append, List.length_cons]
    omega
  · intro pk hpk
    obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp hpk
    exact (hkeys key hkey).1
  · exact htable.1.le
  · exact htable.2

/-- The polynomial-time unary bounds produced by `exists_leveledAdversary_overhead` are each
computable in polynomial time in unary whenever `budget` and `capacity` are. -/
theorem computableInPolyTime_overheadBudgets {budget capacity : ℕ → ℕ}
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary)
    (c_kg d_kg c_enc d_enc c_ch d_ch c_gu d_gu : ℕ) :
    let pkBound (n : ℕ) := c_kg * (n + 1) ^ d_kg
    let ctBound (n : ℕ) := c_enc * (2 * n + 2 * pkBound n + 5) ^ d_enc
    let pubLen (n : ℕ) :=
      publicKeyLengthBound (2 * budget n) (capacity n) (pkBound n) (ctBound n)
    let chooseCoins (n : ℕ) := c_ch * (2 * n + pubLen n + 2) ^ d_ch
    let guessCoins (n : ℕ) :=
      c_gu * (2 * n + 2 * chooseCoins n + ctBound n + 4) ^ d_gu
    ComputableInPolyTime pkBound encUnary encUnary ∧
    ComputableInPolyTime ctBound encUnary encUnary ∧
    ComputableInPolyTime chooseCoins encUnary encUnary ∧
    ComputableInPolyTime guessCoins encUnary encUnary := by
  have hconst (k : ℕ) : ComputableInPolyTime (fun _ : ℕ => k) encUnary encUnary :=
    ComputableInPolyTime.const k
  have hidN : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := ComputableInPolyTime.id'
  let powMul (c d : ℕ) {f} (hf : ComputableInPolyTime f encUnary encUnary) :=
    (hconst c).unary_mul' ((ComputableInPolyTime.unary_pow d).comp hf)
  let twoMul {f} (hf : ComputableInPolyTime f encUnary encUnary) := (hconst 2).unary_mul' hf
  have hpk := powMul c_kg d_kg (hidN.unary_add' (hconst 1))
  have hct := powMul c_enc d_enc (((twoMul hidN).unary_add' (twoMul hpk)).unary_add' (hconst 5))
  have hdepth := twoMul hbudget
  have hpub := ((twoMul ((hdepth.unary_add' (hconst 1)).unary_mul'
      ((twoMul hpk).unary_add' (hconst 1)))).unary_add' (hconst 1)).unary_add'
    (hdepth.unary_mul' ((twoMul (hcapacity.unary_mul'
      ((twoMul hct).unary_add' (hconst 1)))).unary_add' (hconst 1)))
  have hch := powMul c_ch d_ch (((twoMul hidN).unary_add' hpub).unary_add' (hconst 2))
  have hgu := powMul c_gu d_gu
    ((((twoMul hidN).unary_add' (twoMul hch)).unary_add' hct).unary_add' (hconst 4))
  exact ⟨hpk, hct, hch, hgu⟩

/-- Bounded modular decoding `min b (binaryValue s % b)` is polynomial time in unary whenever
the modulus `b` and bit string `s` are computable in polynomial time. -/
theorem computableInPolyTime_min_binaryValue_mod {α : Type} {input : α ↪ List Bool}
    {b : α → ℕ} {s : α → List Bool}
    (hb : ComputableInPolyTime b input encUnary)
    (hs : ComputableInPolyTime s input encBits) :
    ComputableInPolyTime (fun a => min (b a) (BitString.binaryValue (s a) % b a))
      input encUnary := by
  realize_ppt

end Cslib.Crypto.Homomorphic.Leveled

/-! ### Encrypted-link choice replay -/

namespace Cslib.Crypto.Homomorphic.Scheme

/-- Replay the choice at supplied coordinates. Every key gets its own `keyCoins`-bit block;
the caller's total evaluator determines the behavior on short or malformed tapes. -/
@[expose] def chooseLinkAtCoins (evaluateKey : ℕ → List Bool → List Bool × List Bool)
    (n keyCoins beforeCount afterCount bitIndex : ℕ) (challengePk tape : List Bool) :
    Encryption.ChoiceOut Bool :=
  let before := (BitString.listRows beforeCount keyCoins
    (tape.take (beforeCount * keyCoins))).map (evaluateKey n)
  let remaining := tape.drop (beforeCount * keyCoins)
  let predecessor := evaluateKey n (remaining.take keyCoins)
  let after := (BitString.listRows afterCount keyCoins (remaining.drop keyCoins)).map
    (evaluateKey n)
  if bitIndex < predecessor.2.length then
    { msg₀ := predecessor.2.getD bitIndex false, msg₁ := false,
      state := activeLinkState before predecessor challengePk after bitIndex }
  else rejectLinkChoice

/-- Replay the existing modular link selection. The first two blocks supply the reverse-link
and bit indices; the remaining blocks supply all `depth` known keys in an active branch. -/
@[expose] def chooseModLinkCoins (evaluateKey : ℕ → List Bool → List Bool × List Bool)
    (n indexCoins keyCoins depth capacity : ℕ) (challengePk tape : List Bool) :
    Encryption.ChoiceOut Bool :=
  let reverseIndex := min depth (BitString.binaryValue (tape.take indexCoins) % depth)
  let remaining := tape.drop indexCoins
  let bitIndex := min capacity (BitString.binaryValue (remaining.take indexCoins) % capacity)
  if reverseIndex < depth then
    if bitIndex < capacity then
      chooseLinkAtCoins evaluateKey n keyCoins (depth - reverseIndex - 1) reverseIndex bitIndex
        challengePk (remaining.drop indexCoins)
    else rejectLinkChoice
  else rejectLinkChoice

/-- The original fixed-coordinate choice is realized from one independent component seed per
generated key. No fixed key width, security, or correctness assumption is needed. -/
theorem eval_chooseLinkAt_eq_map_coins (E : Scheme)
    (evaluateKey : ℕ → List Bool → List Bool × List Bool)
    (n keyCoins beforeCount afterCount bitIndex : ℕ) (challengePk : List Bool)
    (hkey : ProbComp.eval (E.keyGen n) =
      (BitString.uniformList keyCoins).map (evaluateKey n)) :
    ProbComp.eval (E.chooseLinkAt n beforeCount afterCount bitIndex challengePk) =
      (BitString.uniformList ((beforeCount + afterCount + 1) * keyCoins)).map
        (chooseLinkAtCoins evaluateKey n keyCoins beforeCount afterCount bitIndex challengePk) := by
  rw [show (beforeCount + afterCount + 1) * keyCoins =
    beforeCount * keyCoins + (keyCoins + afterCount * keyCoins) by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega]
  unfold chooseLinkAtCoins
  dsimp only
  rw [BitString.uniformList_map_split3 (beforeCount * keyCoins) keyCoins (afterCount * keyCoins)
    (fun front middle back =>
      if bitIndex < (evaluateKey n middle).2.length then
        { msg₀ := (evaluateKey n middle).2.getD bitIndex false, msg₁ := false,
          state := activeLinkState
            ((BitString.listRows beforeCount keyCoins front).map (evaluateKey n))
            (evaluateKey n middle) challengePk
            ((BitString.listRows afterCount keyCoins back).map (evaluateKey n)) bitIndex }
      else rejectLinkChoice)]
  simp only [pmf_norm, chooseLinkAt,
    ProbComp.eval_replicate_of_uniformList beforeCount keyCoins _ _ hkey,
    ProbComp.eval_replicate_of_uniformList afterCount keyCoins _ _ hkey, hkey]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
  split <;> rfl

/-- The original modular choice is realized by two index blocks and one key block per level.
This includes zero ranges and preserves the bias of modular reduction for every modulus. -/
theorem eval_modLinkAdversary_choose_eq_map_coins (E : Scheme)
    (evaluateKey : ℕ → List Bool → List Bool × List Bool)
    (coins depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n keyCoins : ℕ) (challengePk : List Bool)
    (hkey : ProbComp.eval (E.keyGen n) =
      (BitString.uniformList keyCoins).map (evaluateKey n)) :
    ProbComp.eval ((E.modLinkAdversary coins depth capacity test).choose n challengePk) =
      (BitString.uniformList (2 * coins n + depth n * keyCoins)).map
        (chooseModLinkCoins evaluateKey n (coins n) keyCoins (depth n) (capacity n)
          challengePk) := by
  let index (bound : ℕ) (tape : List Bool) := min bound (BitString.binaryValue tape % bound)
  rw [show 2 * coins n + depth n * keyCoins = coins n + (coins n + depth n * keyCoins) by omega]
  unfold chooseModLinkCoins
  dsimp only
  rw [BitString.uniformList_map_split3 (coins n) (coins n) (depth n * keyCoins)
    (fun first second rest =>
      if index (depth n) first < depth n then
        if index (capacity n) second < capacity n then
          chooseLinkAtCoins evaluateKey n keyCoins (depth n - index (depth n) first - 1)
            (index (depth n) first) (index (capacity n) second) challengePk rest
        else rejectLinkChoice
      else rejectLinkChoice)]
  simp only [pmf_norm, modLinkAdversary, ProbComp.sampleModIndex, ProbComp.sampleModNat,
    ProbComp.sampleBinaryNat, BitString.eval_sampleList]
  refine congrArg _ (funext fun first => congrArg _ (funext fun second => ?_))
  split_ifs with hi hj
  · have hidx : depth n - index (depth n) first - 1 + index (depth n) first + 1 = depth n := by
      dsimp only [index]
      omega
    simpa only [hidx, index] using
      E.eval_chooseLinkAt_eq_map_coins evaluateKey n keyCoins
        (depth n - index (depth n) first - 1) (index (depth n) first)
        (index (capacity n) second) challengePk hkey
  all_goals
    rw [ProbComp.eval_pure]
    exact (PMF.map_const _ _).symm

/-- Replay is polynomial time in unary coordinates and key budget, the challenge word, and the
supplied tape whenever the component key evaluator is polynomial time. -/
@[fun_prop] theorem computableInPolyTime_chooseLinkAtCoins
    {evaluateKey : ℕ → List Bool → List Bool × List Bool}
    (hevaluate : ComputableInPolyTime (fun (n, tape) => evaluateKey n tape)
      (encProd encUnary encBits) (encProd encBits encBits))
    {α : Type} {input : α ↪ List Bool}
    {n keyCoins beforeCount afterCount bitIndex : α → ℕ}
    {challengePk tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hkeyCoins : ComputableInPolyTime keyCoins input encUnary)
    (hbefore : ComputableInPolyTime beforeCount input encUnary)
    (hafter : ComputableInPolyTime afterCount input encUnary)
    (hindex : ComputableInPolyTime bitIndex input encUnary)
    (hpk : ComputableInPolyTime challengePk input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => chooseLinkAtCoins evaluateKey (n a) (keyCoins a)
      (beforeCount a) (afterCount a) (bitIndex a) (challengePk a) (tape a))
      input (Encryption.encChoiceOut encBool) := by
  realize_ppt [chooseLinkAtCoins, activeLinkState, rejectLinkChoice]

/-- Modular replay uses binary division followed by a unary cap; its clock is polynomial in
all supplied unary parameters and words, including for a zero depth or capacity. -/
@[fun_prop] theorem computableInPolyTime_chooseModLinkCoins
    {evaluateKey : ℕ → List Bool → List Bool × List Bool}
    (hevaluate : ComputableInPolyTime (fun (n, tape) => evaluateKey n tape)
      (encProd encUnary encBits) (encProd encBits encBits))
    {α : Type} {input : α ↪ List Bool}
    {n indexCoins keyCoins depth capacity : α → ℕ}
    {challengePk tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hindexCoins : ComputableInPolyTime indexCoins input encUnary)
    (hkeyCoins : ComputableInPolyTime keyCoins input encUnary)
    (hdepth : ComputableInPolyTime depth input encUnary)
    (hcapacity : ComputableInPolyTime capacity input encUnary)
    (hpk : ComputableInPolyTime challengePk input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => chooseModLinkCoins evaluateKey (n a) (indexCoins a)
      (keyCoins a) (depth a) (capacity a) (challengePk a) (tape a))
      input (Encryption.encChoiceOut encBool) := by
  have _ := Leveled.computableInPolyTime_min_binaryValue_mod hdepth
    (ComputableInPolyTime.bitsTakeWithInput htape hindexCoins)
  have _ := Leveled.computableInPolyTime_min_binaryValue_mod hcapacity
    (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput htape hindexCoins) hindexCoins)
  realize_ppt [chooseModLinkCoins, rejectLinkChoice]

/-- A strict-PPT key generator supplies a concrete polynomial component budget. The resulting
native evaluator realizes the original modular choice from a tape of
`2 * coins n + depth n * (c * (n + 1) ^ d)` fair bits. This is a coin-realization theorem, not
an explicit multiplicative machine-time comparison with the adversary. -/
theorem exists_modLinkAdversary_choose_coin_evaluator {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    {coins depth capacity : ℕ → ℕ}
    (hcoins : ComputableInPolyTime coins encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    ∃ (c d : ℕ) (evaluateKey : ℕ → List Bool → List Bool × List Bool),
      ComputableInPolyTime (fun ((n, pk), tape) =>
        chooseModLinkCoins evaluateKey n (coins n) (c * (n + 1) ^ d) (depth n) (capacity n)
          pk tape)
        Leveled.encChooseCoinsInput (Encryption.encChoiceOut encBool) ∧
      ∀ n pk,
        ProbComp.eval ((E.modLinkAdversary coins depth capacity test).choose n pk) =
          (BitString.uniformList (2 * coins n + depth n * (c * (n + 1) ^ d))).map
            (chooseModLinkCoins evaluateKey n (coins n) (c * (n + 1) ^ d)
              (depth n) (capacity n) pk) := by
  obtain ⟨c, d, evaluateKey, hevaluate, _, hlaw⟩ := hkeyGen.exists_total_seeded_evaluator
  have hn := (ComputableInPolyTime.id' (encIn := Leveled.encChooseCoinsInput)).fst'.fst'
  exact ⟨c, d, evaluateKey,
    computableInPolyTime_chooseModLinkCoins hevaluate hn (hcoins.comp hn)
      ((ComputableInPolyTime.const c).unary_mul'
        ((ComputableInPolyTime.unary_pow d).comp (hn.unary_add' (ComputableInPolyTime.const 1))))
      (hdepth.comp hn) (hcapacity.comp hn)
      ComputableInPolyTime.id'.fst'.snd' ComputableInPolyTime.id'.snd',
    fun n pk => E.eval_modLinkAdversary_choose_eq_map_coins _ _ _ _ _ _ _ _ (hlaw n _ (by simp))⟩

end Cslib.Crypto.Homomorphic.Scheme

/-! ### Zero-link choice replay -/

namespace Cslib.Crypto.Homomorphic.Leveled

/-- Replay independent key blocks, padded zero-link encryption blocks and the final choice.
At depth zero the first two regions are empty; the adversary still receives the singleton key. -/
@[expose] def zeroLinkChooseCoins
    (evaluateKey : ℕ → List Bool → List Bool × List Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (n depth capacity keyCoins encCoins : ℕ) (challengePk tape : List Bool) :
    Encryption.ChoiceOut Bool :=
  let rest := (BitString.listRows depth keyCoins (tape.take (depth * keyCoins))).map
    (evaluateKey n)
  let remaining := tape.drop (depth * keyCoins)
  let links := Scheme.encryptKeyLinksCoins evaluateEncrypt n encCoins capacity true
    ((challengePk, (rest.headD ([], [])).2) :: rest)
    (remaining.take (depth * capacity * encCoins))
  evaluateChoose (n, encPublicKey (challengePk :: rest.map Prod.fst, links))
    (remaining.drop (depth * capacity * encCoins))

/-- The zero-link artifact obeys the same serialized-size bound, including the empty chain.
The placeholder first secret takes its width from the first generated key, or is empty. -/
theorem length_encPublicKey_support_zeroLink_le {E : Scheme} {n capacity pkBound ctBound : ℕ}
    {challengePk : List Bool} {rest : List (List Bool × List Bool)}
    (hpk : challengePk.length ≤ pkBound)
    (hkeys : ∀ key ∈ rest, key.1.length ≤ pkBound ∧ key.2.length ≤ capacity)
    (hencrypt : ∀ pk, pk.length ≤ pkBound → ∀ bit ciphertext,
      ciphertext ∈ (ProbComp.eval (E.encrypt n pk bit)).support → ciphertext.length ≤ ctBound)
    {links : List (List (List Bool))}
    (hlinks : links ∈ (ProbComp.eval
      (E.encryptZeroKeyLinks n ((challengePk, (rest.headD ([], [])).2) :: rest))).support) :
    (encPublicKey (challengePk :: rest.map Prod.fst, links)).length ≤
      publicKeyLengthBound rest.length capacity pkBound ctBound := by
  have hhead : (rest.headD ([], [])).2.length ≤ capacity := by
    cases rest with | nil => simp | cons key _ => exact (hkeys key (by simp)).2
  have hlinksInfo := Scheme.length_and_mem_of_mem_support_encryptZeroKeyLinks
    (E := E) (width := capacity) (ctBound := ctBound)
    (List.forall_mem_cons (a := (challengePk, (rest.headD ([], [])).2)).mpr
      ⟨⟨hhead, hencrypt challengePk hpk⟩,
        fun key hkey => ⟨(hkeys key hkey).2, hencrypt _ (hkeys key hkey).1⟩⟩) hlinks
  exact length_encPublicKey_le rest.length capacity pkBound ctBound _ _ (by simp)
    (List.forall_mem_cons.mpr ⟨hpk, List.forall_mem_map.mpr fun key hkey => (hkeys key hkey).1⟩)
    (by simpa using hlinksInfo.1.le) hlinksInfo.2

/-- Exact choice replay using laws only at generated keys and bounded public artifacts.
Padding reserves `capacity` encryptions per link, independently even for repeated keys. -/
theorem eval_zeroLinkAdversary_choose_eq_map_coins (E : Scheme)
    (adversary : Encryption.Adversary) (depth : ℕ → ℕ)
    (evaluateKey : ℕ → List Bool → List Bool × List Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (n capacity pkBound encCoins keyCoins chooseCoins : ℕ) {ctBound : ℕ} (challengePk : List Bool)
    (hpk : challengePk.length ≤ pkBound)
    (hkey : ProbComp.eval (E.keyGen n) =
      (BitString.uniformList keyCoins).map (evaluateKey n))
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
      key.1.length ≤ pkBound ∧ key.2.length ≤ capacity)
    (hencrypt : ∀ pk, pk.length ≤ pkBound → ∀ message,
      ProbComp.eval (E.encrypt n pk message) =
        (BitString.uniformList encCoins).map (evaluateEncrypt (n, pk, message)) ∧
      ∀ ciphertext ∈ (ProbComp.eval (E.encrypt n pk message)).support,
        ciphertext.length ≤ ctBound)
    (hchoose : ∀ artifact, (encPublicKey artifact).length ≤
        publicKeyLengthBound (depth n) capacity pkBound ctBound →
      ProbComp.eval (adversary.choose n (encPublicKey artifact)) =
        (BitString.uniformList chooseCoins).map
          (evaluateChoose (n, encPublicKey artifact))) :
    ProbComp.eval ((zeroLinkAdversary E depth adversary).choose n challengePk) =
      (BitString.uniformList (depth n * keyCoins +
        (depth n * capacity * encCoins + chooseCoins))).map
        (zeroLinkChooseCoins evaluateKey evaluateEncrypt evaluateChoose n (depth n) capacity
          keyCoins encCoins challengePk) := by
  simp only [zeroLinkAdversary, ProbComp.eval_bind]
  apply Eq.trans
  · apply PMF.bind_congr_on_support
    · intro rest hrest
      obtain ⟨hlength, hrestKeys⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hrest
      have hhead : (rest.headD ([], [])).2.length ≤ capacity := by
        cases rest with | nil => simp | cons k _ => exact (hkeys k (hrestKeys k (by simp))).2
      have hparticipants : ∀ key ∈ (challengePk, (rest.headD ([], [])).2) :: rest,
          key.1.length ≤ pkBound ∧ key.2.length ≤ capacity :=
        List.forall_mem_cons.mpr ⟨⟨hpk, hhead⟩, fun key hmem => hkeys key (hrestKeys key hmem)⟩
      refine (PMF.bind_congr_on_support _ _ _ fun links hlinks => hchoose _ ?_).trans ?_
      · exact hlength ▸ length_encPublicKey_support_zeroLink_le hpk
          (fun key hmem => hkeys key (hrestKeys key hmem))
          (fun pk hpk bit => (hencrypt pk hpk bit).2) hlinks
      have hlinks := E.eval_encryptKeyLinks_eq_map_coins evaluateEncrypt n encCoins capacity true
        ((challengePk, (rest.headD ([], [])).2) :: rest)
        (fun key hmem => (hparticipants key hmem).2)
        (fun key hmem bit => (hencrypt key.1 (hparticipants key hmem).1 bit).1)
      simp only [List.tail_cons, List.length_zip, List.length_cons, Nat.min_eq_right
        (Nat.le_succ _), hlength, ← Nat.mul_assoc, ↓reduceIte] at hlinks
      rw [hlinks, PMF.bind_map]
  · rw [ProbComp.eval_replicate_of_uniformList (depth n) keyCoins _ _ hkey, PMF.bind_map]
    unfold zeroLinkChooseCoins
    dsimp only [Function.comp_def]
    exact (BitString.uniformList_map_split3 _ _ _ _).symm

/-- The saved state of an actual zero-link choice is bounded by its bounded-artifact choice
envelope. This is a support statement about the original choice, independent of its replay. -/
theorem zeroLinkAdversary_choose_state_length_le (E : Scheme)
    (adversary : Encryption.Adversary) (depth : ℕ → ℕ)
    (n capacity pkBound ctBound chooseBound : ℕ) (challengePk : List Bool)
    (hpk : challengePk.length ≤ pkBound)
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
      key.1.length ≤ pkBound ∧ key.2.length ≤ capacity)
    (hencrypt : ∀ pk, pk.length ≤ pkBound → ∀ bit ciphertext,
      ciphertext ∈ (ProbComp.eval (E.encrypt n pk bit)).support → ciphertext.length ≤ ctBound)
    (hchoose : ∀ artifact, (encPublicKey artifact).length ≤
        publicKeyLengthBound (depth n) capacity pkBound ctBound →
      ∀ choice ∈ (ProbComp.eval (adversary.choose n (encPublicKey artifact))).support,
        choice.state.length ≤ chooseBound)
    {choice : Encryption.ChoiceOut Bool}
    (hchoice : choice ∈ (ProbComp.eval
      ((zeroLinkAdversary E depth adversary).choose n challengePk)).support) :
    choice.state.length ≤ chooseBound := by
  supp_cases hchoice [zeroLinkAdversary, ProbComp.mem_support_replicate_iff] with
    ⟨rest, ⟨hlength, hrestKeys⟩, links, hlinks, hchoice⟩
  exact hchoose _ (hlength ▸ length_encPublicKey_support_zeroLink_le hpk
    (fun key hmem => hkeys key (hrestKeys key hmem)) hencrypt hlinks) choice hchoice

/-- Zero-link replay is native polynomial time in every supplied parameter, key and tape.
It retains the original head-default behavior on an empty generated key list. -/
@[fun_prop] theorem computableInPolyTime_zeroLinkChooseCoins
    {evaluateKey : ℕ → List Bool → List Bool × List Bool}
    {evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
    (hkey : ComputableInPolyTime (fun (n, tape) => evaluateKey n tape)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hencrypt : ComputableInPolyTime (fun (input, tape) => evaluateEncrypt input tape)
      encBitEncryptionSeed encBits)
    (hchoose : ComputableInPolyTime (fun (input, tape) => evaluateChoose input tape)
      encChooseCoinsInput (Encryption.encChoiceOut encBool))
    {α : Type} {input : α ↪ List Bool} {n depth capacity keyCoins encCoins : α → ℕ}
    {challengePk tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hdepth : ComputableInPolyTime depth input encUnary)
    (hcapacity : ComputableInPolyTime capacity input encUnary)
    (hkeyCoins : ComputableInPolyTime keyCoins input encUnary)
    (hencCoins : ComputableInPolyTime encCoins input encUnary)
    (hpk : ComputableInPolyTime challengePk input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => zeroLinkChooseCoins evaluateKey evaluateEncrypt evaluateChoose
      (n a) (depth a) (capacity a) (keyCoins a) (encCoins a) (challengePk a) (tape a))
      input (Encryption.encChoiceOut encBool) := by
  realize_ppt [zeroLinkChooseCoins]

/-! ### Adaptive public-key game replay -/

/-- Replay message selection, challenge encryption, and guessing with disjoint seed blocks.
The original saved state and the `false` ciphertext tag are passed to the guessing evaluator. -/
@[expose] def publicKeyGameCoins
    (evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (bit : Bool) (chooseCoins encCoins : ℕ)
    (input : ℕ × List (List Bool) × List (List (List Bool))) (tape : List Bool) : Bool :=
  let (n, artifact) := input
  let (pks, _) := artifact
  let choice := evaluateChoose (n, encPublicKey artifact) (tape.take chooseCoins)
  let remaining := tape.drop chooseCoins
  let ciphertext := evaluateEncrypt (n, pks.getD 0 [],
    if bit then choice.msg₁ else choice.msg₀)
    (remaining.take encCoins)
  evaluateGuess (n, choice.state, false :: ciphertext)
    (remaining.drop encCoins)

/-- Component laws realize the original adaptive game exactly. No correctness or security
assumption is needed, and the saved state may depend on the sampled messages. The guessing
law is required only on the correlated supported choice/ciphertext pairs. -/
theorem eval_publicKeyGame_eq_map_coins (E : Scheme) (adversary : Encryption.Adversary)
    (evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (bit : Bool) (n chooseCoins encCoins guessCoins : ℕ)
    (artifact : List (List Bool) × List (List (List Bool)))
    (hchoose : ProbComp.eval (adversary.choose n (encPublicKey artifact)) =
      (BitString.uniformList chooseCoins).map (evaluateChoose (n, encPublicKey artifact)))
    (hencrypt : ∀ message, ProbComp.eval (E.encrypt n (artifact.1.getD 0 []) message) =
      (BitString.uniformList encCoins).map
        (evaluateEncrypt (n, artifact.1.getD 0 [], message)))
    (hguess : ∀ choice ∈ (ProbComp.eval (adversary.choose n (encPublicKey artifact))).support,
      ∀ ciphertext ∈ (ProbComp.eval (E.encrypt n (artifact.1.getD 0 [])
        (if bit then choice.msg₁ else choice.msg₀))).support,
      ProbComp.eval (adversary.guess n choice.state (false :: ciphertext)) =
        (BitString.uniformList guessCoins).map
          (evaluateGuess (n, choice.state, false :: ciphertext))) :
    ProbComp.eval (publicKeyGame E adversary bit n artifact) =
      (BitString.uniformList (chooseCoins + (encCoins + guessCoins))).map
        (publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess bit chooseCoins encCoins
          (n, artifact)) := by
  simp only [publicKeyGame, ProbComp.eval_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun choice hchoice =>
    PMF.bind_congr_on_support _ _ _ (hguess choice hchoice)).trans ?_
  simp only [hchoose, hencrypt, PMF.bind_map, Function.comp_def]
  unfold publicKeyGameCoins
  dsimp only
  exact (BitString.uniformList_map_split3 _ _ _ _).symm

/-- The concrete adaptive-game replay is native polynomial time in the public artifact,
parameter, tape, and unary component budgets. -/
@[fun_prop] theorem computableInPolyTime_publicKeyGameCoins
    {evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
    {evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool}
    (hchoose : ComputableInPolyTime (fun (input, tape) => evaluateChoose input tape)
      encChooseCoinsInput (Encryption.encChoiceOut encBool))
    (hencrypt : ComputableInPolyTime (fun (input, tape) => evaluateEncrypt input tape)
      encBitEncryptionSeed encBits)
    (hguess : ComputableInPolyTime (fun (input, tape) => evaluateGuess input tape)
      encGuessCoinsInput encBool)
    (bit : Bool) {α : Type} {input : α ↪ List Bool} {n chooseCoins encCoins : α → ℕ}
    {artifact : α → List (List Bool) × List (List (List Bool))} {tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hchooseCoins : ComputableInPolyTime chooseCoins input encUnary)
    (hencCoins : ComputableInPolyTime encCoins input encUnary)
    (hartifact : ComputableInPolyTime artifact input encPublicKey)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess
      bit (chooseCoins a) (encCoins a) (n a, artifact a) (tape a)) input encBool := by
  realize_ppt [publicKeyGameCoins]

end Cslib.Crypto.Homomorphic.Leveled

/-! ### Guessing-stage replay and strict-PPT overhead -/

namespace Cslib.Crypto.Homomorphic.Scheme

/-- Modular selection preserves the original choice support, including rejected coordinates.
An active choice stores exactly `depth` known keys and a valid selected secret bit. -/
theorem modLinkAdversary_choose_support (E : Scheme) (coins depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n : ℕ) (challengePk : List Bool) (choice : Encryption.ChoiceOut Bool)
    (hchoice : choice ∈ (ProbComp.eval
      ((E.modLinkAdversary coins depth capacity test).choose n challengePk)).support) :
    choice = rejectLinkChoice ∨ ∃ before predecessor after cut,
      before.length + after.length + 1 = depth n ∧
      (∀ key ∈ before ++ predecessor :: after, key ∈ (ProbComp.eval (E.keyGen n)).support) ∧
      cut < capacity n ∧ cut < predecessor.2.length ∧
      choice =
        { msg₀ := predecessor.2.getD cut false, msg₁ := false,
          state := activeLinkState before predecessor challengePk after cut } := by
  supp_cases hchoice [modLinkAdversary, apply_ite ProbComp.eval] with
    ⟨_, _, cut, _, ⟨_, ⟨hcut, hchoice⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩⟩
  · rcases E.chooseLinkAt_support n _ _ cut challengePk choice hchoice with h |
      ⟨before, predecessor, after, _, _, hkeys, hbit, hchoice⟩
    · exact Or.inl h
    · exact Or.inr ⟨before, predecessor, after, cut, by omega, hkeys, hcut, hbit, hchoice⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- The original modular reduction's guess is realized with the existing concrete budget,
for every supported choice and every supplied challenge ciphertext. Validity and chain length
come from the actual choice sampler; the hypotheses concern only component seed laws and
supported generated-key widths. This does not yet assemble the unified reduction's selector. -/
theorem eval_modLinkAdversary_guess_eq_map_coins (E : Scheme)
    (adversary : Encryption.Adversary) (coins depth capacity : ℕ → ℕ)
    (evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (bit : Bool) (n chooseCoins encCoins guessCoins : ℕ)
    (challengePk challenge : List Bool) (choice : Encryption.ChoiceOut Bool)
    (hchoice : choice ∈ (ProbComp.eval ((E.modLinkAdversary coins depth capacity
      (Leveled.publicKeyGame E adversary bit)).choose n challengePk)).support)
    (hwidth : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support, key.2.length ≤ capacity n)
    (hchoose : ∀ artifact, ProbComp.eval (adversary.choose n (Leveled.encPublicKey artifact)) =
      (BitString.uniformList chooseCoins).map
        (evaluateChoose (n, Leveled.encPublicKey artifact)))
    (hencrypt : ∀ pk message, ProbComp.eval (E.encrypt n pk message) =
      (BitString.uniformList encCoins).map (evaluateEncrypt (n, pk, message)))
    (hguess : ∀ state ciphertext, ProbComp.eval (adversary.guess n state (false :: ciphertext)) =
      (BitString.uniformList guessCoins).map (evaluateGuess (n, state, false :: ciphertext))) :
    ProbComp.eval ((E.modLinkAdversary coins depth capacity
      (Leveled.publicKeyGame E adversary bit)).guess n choice.state challenge) =
      (BitString.uniformList (Leveled.leveledGuessCoinBudget (depth n) (capacity n)
        encCoins chooseCoins guessCoins)).map
        (guessLinkCoins evaluateEncrypt
          (Leveled.publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess bit
            chooseCoins encCoins) n encCoins (capacity n) choice.state challenge) := by
  rcases E.modLinkAdversary_choose_support coins depth capacity _ n challengePk choice hchoice
    with rfl | ⟨before, predecessor, after, cut, hlength, hkeys, _, hcut, rfl⟩
  · simp only [modLinkAdversary, rejectLinkChoice, guessLink_reject, ProbComp.eval_pure,
      guessLinkCoins, linkStateDecoder_decode_reject, Bool.false_eq_true, ↓reduceIte,
      PMF.map, Function.comp_def, PMF.bind_const]
  have hpred := hwidth predecessor (hkeys predecessor (by simp))
  have hsize : ((before.length + after.length + 1) * capacity n - 1) * encCoins +
      (chooseCoins + (encCoins + guessCoins)) =
      Leveled.leveledGuessCoinBudget (depth n) (capacity n) encCoins chooseCoins guessCoins := by
    rw [hlength, Leveled.leveledGuessCoinBudget]
    cases h : depth n * capacity n with
    | zero => exact absurd h (Nat.mul_pos (by omega) (by omega)).ne'
    | succ k =>
      rw [Nat.add_sub_cancel, Nat.succ_mul]
      omega
  simpa only [modLinkAdversary, hsize] using
    E.eval_guessLink_active_eq_map_coins (Leveled.publicKeyGame E adversary bit)
      evaluateEncrypt
      (Leveled.publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess bit
        chooseCoins encCoins) n encCoins (chooseCoins + (encCoins + guessCoins)) (capacity n)
      before predecessor challengePk after cut challenge hcut
      (fun key hkey => hwidth key (hkeys key hkey))
      (fun pk _ message => hencrypt pk message)
      (fun _ _ => Leveled.eval_publicKeyGame_eq_map_coins E adversary evaluateChoose
        evaluateEncrypt evaluateGuess bit n chooseCoins encCoins guessCoins _ (hchoose _)
          (hencrypt _) (fun chosen _ ciphertext _ => hguess chosen.state ciphertext))

/-- The complete link-guess replay has a native deterministic certificate when component
replays and unary budget families do. Its input includes the complete saved context, challenge,
and tape; no validity restriction is needed for this total computational certificate. -/
@[fun_prop] theorem computableInPolyTime_modLinkGuessCoins
    {evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
    {evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool}
    (hchoose : ComputableInPolyTime (fun (input, tape) => evaluateChoose input tape)
      Leveled.encChooseCoinsInput (Encryption.encChoiceOut encBool))
    (hencrypt : ComputableInPolyTime (fun (input, tape) => evaluateEncrypt input tape)
      Leveled.encBitEncryptionSeed encBits)
    (hguess : ComputableInPolyTime (fun (input, tape) => evaluateGuess input tape)
      Leveled.encGuessCoinsInput encBool)
    (bit : Bool) {chooseCoins encCoins capacity : ℕ → ℕ}
    (hchooseCoins : ComputableInPolyTime chooseCoins encUnary encUnary)
    (hencCoins : ComputableInPolyTime encCoins encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    {state challenge tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hstate : ComputableInPolyTime state input encBits)
    (hchallenge : ComputableInPolyTime challenge input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => guessLinkCoins evaluateEncrypt
      (fun p seed => Leveled.publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess
        bit (chooseCoins p.1) (encCoins p.1) p seed) (n a) (encCoins (n a)) (capacity (n a))
        (state a) (challenge a) (tape a)) input encBool := by
  realize_ppt

/-- The original supported guess uses only bounded keys, artifacts, states and tagged
ciphertexts. All component laws are restricted to these bounds; no globally fixed-n replay law
is assumed. The challenge-length premise is discharged by encryption support in the native
application. -/
theorem eval_modLinkAdversary_guess_eq_map_coins_of_bounds (E : Scheme)
    (adversary : Encryption.Adversary) (coins depth capacity : ℕ → ℕ)
    (evaluateChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (bit : Bool) (n pkBound encCoins chooseCoins guessCoins : ℕ) {ctBound stateBound : ℕ}
    (target : List Bool × List Bool) (challenge : List Bool)
    (choice : Encryption.ChoiceOut Bool)
    (hkey : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
      key.1.length ≤ pkBound ∧ key.2.length ≤ capacity n)
    (htarget : target ∈ (ProbComp.eval (E.keyGen n)).support)
    (hchoice : choice ∈ (ProbComp.eval ((E.modLinkAdversary coins depth capacity
      (Leveled.publicKeyGame E adversary bit)).choose n target.1)).support)
    (hchallenge : challenge.length ≤ ctBound)
    (hencrypt : ∀ pk, pk.length ≤ pkBound → ∀ message,
      ProbComp.eval (E.encrypt n pk message) =
        (BitString.uniformList encCoins).map (evaluateEncrypt (n, pk, message)) ∧
      ∀ ciphertext ∈ (ProbComp.eval (E.encrypt n pk message)).support,
        ciphertext.length ≤ ctBound)
    (hchoose : ∀ artifact,
      (Leveled.encPublicKey artifact).length ≤
        Leveled.publicKeyLengthBound (depth n) (capacity n) pkBound ctBound →
      ProbComp.eval (adversary.choose n (Leveled.encPublicKey artifact)) =
        (BitString.uniformList chooseCoins).map
          (evaluateChoose (n, Leveled.encPublicKey artifact)) ∧
      ∀ chosen ∈ (ProbComp.eval (adversary.choose n (Leveled.encPublicKey artifact))).support,
        chosen.state.length ≤ stateBound)
    (hguess : ∀ state ciphertext, state.length ≤ stateBound → ciphertext.length ≤ ctBound + 1 →
      ProbComp.eval (adversary.guess n state ciphertext) =
        (BitString.uniformList guessCoins).map (evaluateGuess (n, state, ciphertext))) :
    ProbComp.eval ((E.modLinkAdversary coins depth capacity
      (Leveled.publicKeyGame E adversary bit)).guess n choice.state challenge) =
      (BitString.uniformList (Leveled.leveledGuessCoinBudget (depth n) (capacity n)
        encCoins chooseCoins guessCoins)).map
        (guessLinkCoins evaluateEncrypt
          (Leveled.publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess bit
            chooseCoins encCoins) n encCoins (capacity n) choice.state challenge) := by
  rcases E.modLinkAdversary_choose_support coins depth capacity _ n target.1 choice hchoice
    with rfl | ⟨before, predecessor, after, cut, hlength, hkeys, _, hcut, rfl⟩
  · simp only [modLinkAdversary, rejectLinkChoice, guessLink_reject, ProbComp.eval_pure,
      guessLinkCoins, linkStateDecoder_decode_reject, Bool.false_eq_true, ↓reduceIte,
      PMF.map, Function.comp_def, PMF.bind_const]
  let replacement := (target.1, List.replicate predecessor.2.length false)
  have hparticipants (key) (hmem : key ∈ before ++ predecessor :: replacement :: after) :
      key.1.length ≤ pkBound ∧ key.2.length ≤ capacity n := by
    simp only [List.mem_append, List.mem_cons] at hmem
    rcases hmem with h | rfl | rfl | h
    · exact hkey _ (hkeys _ (by simp [h]))
    · exact hkey _ (hkeys _ (by simp))
    · exact ⟨(hkey target htarget).1,
        by simpa [replacement] using (hkey predecessor (hkeys _ (by simp))).2⟩
    · exact hkey _ (hkeys _ (by simp [h]))
  have hpublic (links) (hlinks : links ∈ (ProbComp.eval
      (E.spliceEncryptedKeyLink n before predecessor replacement after cut challenge)).support) :
      (Leveled.encPublicKey
        ((before ++ predecessor :: replacement :: after).map Prod.fst, links)).length ≤
        Leveled.publicKeyLengthBound (depth n) (capacity n) pkBound ctBound := by
    rw [← hlength]
    exact Leveled.length_encPublicKey_support_splice_le hcut hparticipants
      (fun key hmem message => (hencrypt key.1 (hparticipants key hmem).1 message).2)
      hchallenge hlinks
  have hfirst :
      (((before ++ predecessor :: replacement :: after).map Prod.fst).getD 0 []).length ≤
        pkBound := by
    cases before <;> simpa using (hparticipants _ (by simp)).1
  have htest (links) (hlinks : links ∈ (ProbComp.eval
      (E.spliceEncryptedKeyLink n before predecessor replacement after cut challenge)).support) :
      ProbComp.eval (Leveled.publicKeyGame E adversary bit n
        ((before ++ predecessor :: replacement :: after).map Prod.fst, links)) =
      (BitString.uniformList (chooseCoins + (encCoins + guessCoins))).map
        (Leveled.publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess bit
          chooseCoins encCoins
          (n, (before ++ predecessor :: replacement :: after).map Prod.fst, links)) := by
    have hchosen := hchoose _ (hpublic links hlinks)
    refine Leveled.eval_publicKeyGame_eq_map_coins E adversary evaluateChoose evaluateEncrypt
      evaluateGuess bit n chooseCoins encCoins guessCoins _ hchosen.1
      (fun message => (hencrypt _ hfirst message).1) fun chosen hcSup ct hct =>
        hguess chosen.state (false :: ct) (hchosen.2 chosen hcSup)
          (Nat.succ_le_succ ((hencrypt _ hfirst _).2 ct hct))
  have hsize : ((before.length + after.length + 1) * capacity n - 1) * encCoins +
      (chooseCoins + (encCoins + guessCoins)) =
      Leveled.leveledGuessCoinBudget (depth n) (capacity n) encCoins chooseCoins guessCoins := by
    have := (hkey predecessor (hkeys predecessor (by simp))).2
    have hpos : 1 ≤ depth n * capacity n :=
      Nat.mul_le_mul (by omega : 1 ≤ depth n) (by omega : 1 ≤ capacity n)
    rw [hlength, Leveled.leveledGuessCoinBudget]
    have hmul : (depth n * capacity n - 1) * encCoins + encCoins =
        depth n * capacity n * encCoins := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hpos]
    omega
  simpa only [modLinkAdversary, hsize] using
    E.eval_guessLink_active_eq_map_coins (Leveled.publicKeyGame E adversary bit)
      evaluateEncrypt
      (Leveled.publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess bit
        chooseCoins encCoins) n encCoins (chooseCoins + (encCoins + guessCoins)) (capacity n)
      before predecessor target.1 after cut challenge hcut
      (fun key hmem => (hkey key (hkeys key hmem)).2)
      (fun pk hmem message => (hencrypt pk (by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact (hkey target htarget).1
        · obtain ⟨key, hkeyMem, rfl⟩ := List.mem_map.mp hmem
          exact (hkey key (hkeys key hkeyMem)).1) message).1)
      htest

/-- Native strict-PPT components supply the supported guessing replay and its polynomial
composite seed budget. Base public-key and encryption replay witnesses are derived from the scheme
alone before fixing the adversary, depth budget, or capacity, and adversary component witnesses
are derived before fixing the modular selector coin count or challenge world. The target key and
challenge come from the original key-generation and encryption supports, and the saved choice comes
from the original modular reduction. Thus no security-parameter-only size bound is imposed on
arbitrary attacker-supplied strings. This is an execution-level coin theorem, not Gentry's
multiplicative machine-runtime comparison. -/
theorem exists_modLinkAdversary_guess_coin_evaluator {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit)) :
    ∃ (pkBound encCoins : ℕ → ℕ)
      (evalEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool),
      ComputableInPolyTime pkBound encUnary encUnary ∧
      ComputableInPolyTime encCoins encUnary encUnary ∧
      ComputableInPolyTime (fun (input, tape) => evalEncrypt input tape)
        Leveled.encBitEncryptionSeed encBits ∧
      (∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.1.length ≤ pkBound n) ∧
      (∀ n pk bit, pk.length ≤ pkBound n →
        ProbComp.eval (E.encrypt n pk bit) =
          (BitString.uniformList (encCoins n)).map (evalEncrypt (n, pk, bit)) ∧
        ∀ ct ∈ (ProbComp.eval (E.encrypt n pk bit)).support, ct.length ≤ encCoins n) ∧
      ∀ {adversary : Encryption.Adversary}, adversary.IsPPT →
        ∀ {budget capacity : ℕ → ℕ},
        (∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length ≤ capacity n) →
        ComputableInPolyTime budget encUnary encUnary →
        ComputableInPolyTime capacity encUnary encUnary →
        let pubLen (n : ℕ) :=
          Leveled.publicKeyLengthBound (2 * budget n) (capacity n) (pkBound n) (encCoins n)
        ∃ (chooseCoins guessCoins : ℕ → ℕ)
          (evalChoose : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
          (evalGuess : (ℕ × List Bool × List Bool) → List Bool → Bool),
          ComputableInPolyTime chooseCoins encUnary encUnary ∧
          ComputableInPolyTime guessCoins encUnary encUnary ∧
          ComputableInPolyTime (fun (input, tape) => evalChoose input tape)
            Leveled.encChooseCoinsInput (Encryption.encChoiceOut encBool) ∧
          ComputableInPolyTime (fun (input, tape) => evalGuess input tape)
            Leveled.encGuessCoinsInput encBool ∧
          (∀ n pk', pk'.length ≤ pubLen n →
            ProbComp.eval (adversary.choose n pk') =
              (BitString.uniformList (chooseCoins n)).map (evalChoose (n, pk')) ∧
            ∀ choice ∈ (ProbComp.eval (adversary.choose n pk')).support,
              choice.state.length ≤ chooseCoins n) ∧
          (∀ n state ct', state.length ≤ chooseCoins n → ct'.length ≤ encCoins n + 1 →
            ProbComp.eval (adversary.guess n state ct') =
              (BitString.uniformList (guessCoins n)).map (evalGuess (n, state, ct'))) ∧
          PolynomiallyBounded (fun n => Leveled.leveledGuessCoinBudget (2 * budget n) (capacity n)
            (encCoins n) (chooseCoins n) (guessCoins n)) ∧
          ∀ (coins : ℕ → ℕ) (bit : Bool),
            let evaluate : (ℕ × List Bool × List Bool) → List Bool → Bool :=
              fun (n, state, challenge) tape =>
                guessLinkCoins evalEncrypt
                  (fun input seed => Leveled.publicKeyGameCoins evalChoose evalEncrypt evalGuess
                    bit (chooseCoins input.1) (encCoins input.1) input seed)
                  n (encCoins n) (capacity n) state challenge tape
            ComputableInPolyTime (fun (input, tape) => evaluate input tape)
              Leveled.encGuessCoinsInput encBool ∧
            ∀ n target, target ∈ (ProbComp.eval (E.keyGen n)).support →
              ∀ choice, choice ∈ (ProbComp.eval ((E.modLinkAdversary coins (fun n => 2 * budget n)
                capacity (Leveled.publicKeyGame E adversary bit)).choose n target.1)).support →
              ∀ message challenge,
                challenge ∈ (ProbComp.eval (E.encrypt n target.1 message)).support →
              ProbComp.eval ((E.modLinkAdversary coins (fun n => 2 * budget n) capacity
                (Leveled.publicKeyGame E adversary bit)).guess n choice.state challenge) =
                (BitString.uniformList (Leveled.leveledGuessCoinBudget (2 * budget n) (capacity n)
                  (encCoins n) (chooseCoins n) (guessCoins n))).map
                    (evaluate (n, choice.state, challenge)) := by
  obtain ⟨c_kg, d_kg, _, _, _, _, hkey_len⟩ :=
    hkeyGen.exists_total_seeded_evaluator_with_length
  obtain ⟨c_enc, d_enc, evalEncrypt, hevalEncrypt, _, henc_law, henc_len⟩ :=
    hencrypt.exists_total_seeded_evaluator_with_length
  let pkBound (n : ℕ) := c_kg * (n + 1) ^ d_kg
  let encCoins (n : ℕ) := c_enc * (2 * n + 2 * pkBound n + 5) ^ d_enc
  obtain ⟨hpkBound, hencCoins, _, _⟩ :=
    Leveled.computableInPolyTime_overheadBudgets (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const 0) c_kg d_kg c_enc d_enc 0 0 0 0
  have hkeys_pk (n : ℕ) (keys) (hk : keys ∈ (ProbComp.eval (E.keyGen n)).support) :
      keys.1.length ≤ c_kg * (n + 1) ^ d_kg := by
    have h := hkey_len n keys hk
    enc_len at h
  have henc (n : ℕ) (pk : List Bool) (bit : Bool) (hpk : pk.length ≤ pkBound n) :=
    let hle : c_enc * ((encProd encUnary (encProd encBits encBool) (n, pk, bit)).length + 1) ^
        d_enc ≤ encCoins n :=
      Nat.mul_le_mul_left c_enc (Nat.pow_le_pow_left (by enc_len [List.length_singleton]) d_enc)
    And.intro (henc_law (n, pk, bit) (encCoins n) hle)
      (fun ct hct => (henc_len (n, pk, bit) ct hct).trans hle)
  refine ⟨pkBound, encCoins, evalEncrypt, hpkBound, hencCoins, hevalEncrypt, hkeys_pk, henc, ?_⟩
  intro adversary hadversary budget capacity hcapacity_le hbudget hcapacity
  obtain ⟨c_ch, d_ch, evalChoose, hevalChoose, _, hchoose_law, hchoose_len⟩ :=
    hadversary.choose.on.exists_total_seeded_evaluator_with_length
  obtain ⟨c_gu, d_gu, evalGuess, hevalGuess, _, hguess_law⟩ :=
    hadversary.guess.exists_total_seeded_evaluator
  let pubLen (n : ℕ) :=
    Leveled.publicKeyLengthBound (2 * budget n) (capacity n) (pkBound n) (encCoins n)
  let chooseCoins (n : ℕ) := c_ch * (2 * n + pubLen n + 2) ^ d_ch
  let guessCoins (n : ℕ) := c_gu * (2 * n + 2 * chooseCoins n + encCoins n + 4) ^ d_gu
  obtain ⟨_, _, hchooseCoins, hguessCoins⟩ :=
    Leveled.computableInPolyTime_overheadBudgets hbudget hcapacity
      c_kg d_kg c_enc d_enc c_ch d_ch c_gu d_gu
  have hchoose (n : ℕ) (pk' : List Bool) (hpk' : pk'.length ≤ pubLen n) :=
    let hle : c_ch * ((encProd encUnary encBits (n, pk')).length + 1) ^ d_ch ≤ chooseCoins n :=
      Nat.mul_le_mul_left c_ch (Nat.pow_le_pow_left (by enc_len) d_ch)
    And.intro (hchoose_law (n, pk') (chooseCoins n) hle) fun choice hc =>
      ((Encryption.encChoiceOut_state_length_le encBool choice).trans
        (hchoose_len (n, pk') choice hc)).trans hle
  have hguess (n : ℕ) (state ct' : List Bool)
      (hstate : state.length ≤ chooseCoins n) (hct' : ct'.length ≤ encCoins n + 1) :=
    hguess_law (n, state, ct') (guessCoins n)
      (Nat.mul_le_mul_left c_gu (Nat.pow_le_pow_left (by enc_len) d_gu))
  refine ⟨chooseCoins, guessCoins, evalChoose, evalGuess, hchooseCoins, hguessCoins,
    hevalChoose, hevalGuess, hchoose, hguess,
    Leveled.polynomiallyBounded_leveledGuessCoinBudget
      ((ComputableInPolyTime.const 2).unary_mul' hbudget).polynomiallyBounded
      hcapacity.polynomiallyBounded hencCoins.polynomiallyBounded
      hchooseCoins.polynomiallyBounded hguessCoins.polynomiallyBounded,
    fun coins bit => ⟨?_, fun n target htarget choice hchoice msg challenge hchallenge => ?_⟩⟩
  · have hid := ComputableInPolyTime.id' (encIn := Leveled.encGuessCoinsInput)
    exact computableInPolyTime_modLinkGuessCoins hevalChoose hevalEncrypt hevalGuess bit
      hchooseCoins hencCoins hcapacity hid.fst'.fst' hid.fst'.snd'.fst' hid.fst'.snd'.snd' hid.snd'
  · rw [E.eval_modLinkAdversary_guess_eq_map_coins_of_bounds adversary coins
      (fun n => 2 * budget n) capacity evalChoose evalEncrypt evalGuess bit n (pkBound n)
      (encCoins n) (chooseCoins n) (guessCoins n) target challenge choice
      (fun k hk => ⟨hkeys_pk n k hk, hcapacity_le n k hk⟩) htarget hchoice
      ((henc n target.1 msg (hkeys_pk n target htarget)).2 challenge hchallenge)
      (fun pk hpk m => henc n pk m hpk)
      (fun art hlen => hchoose n (Leveled.encPublicKey art) hlen) (hguess n)]
    congr 1

end Cslib.Crypto.Homomorphic.Scheme
