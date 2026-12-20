/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ChoiceTime
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialQueries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native clocks and supported resource bounds for guessing and whole-game replay

This module develops the native time and workspace bounds for the tagged guessing stage, the
allocated scalar choice bound, the supported guessing envelope, and whole-game replay:

* An active encrypted-link guess separates the splice prefix from the adversary's suffix so that
  only the prefix, the saved link context, and the primitive parameters enter the polynomial
  overhead of the encryption traversal.
* Supported choice and guessing bounds charge each primitive slice and adversary callback at its
  actual supported inputs, with time tracking encryption multiplicity and workspace taking the
  peak component clock.
* Whole-game replay composes all four component clocks along the execution's actual sequence of
  arguments.

## Main definitions

* `Cslib.Crypto.Homomorphic.Leveled.ModLinkGuessJob`: compact primitive input of an active
  encrypted-link splice.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGuessTestInput`: artifact and suffix supplied to
  the adaptive public-key game.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGuessInput.ComponentLaws` and
  `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGuessInput.ComponentBounds`: semantic replay,
  output-length, and scalar resource hypotheses on the three callbacks.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.replayCost` and
  `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.componentBound`: whole-game native
  resource expressions.

## Main results

* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.exists_choiceCost_le_of_allocated`:
  scalar polynomial-plus-linear choice cost bound on allocated tapes.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGuessInput.exists_guess_time_bound` and
  `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGuessInput.exists_supported_guess_envelope`:
  native realization and supported scalar envelope for the tagged guessing stage.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.exists_replayCost` and
  `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.replayCost_le_of_supported`:
  whole-game native realization and supported scalar bound.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Probability Turing.MultiTapeTM
open scoped Scheme

/-- Positive depth and capacity split the guessing coin budget into the `(D * C - 1) * qE` splice
prefix and the `qCh + qE + qGu` adaptive public-key test suffix. -/
theorem leveledGuessCoinBudget_split {D C qE qCh qGu : ℕ} (hD : 0 < D) (hC : 0 < C) :
    (D * C - 1) * qE + (qCh + qE + qGu) = leveledGuessCoinBudget D C qE qCh qGu := by
  have hpos : 1 ≤ D * C := Nat.mul_pos hD hC
  unfold leveledGuessCoinBudget
  have hmul : (D * C - 1) * qE + qE = D * C * qE := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  omega

/-! ## Native costs of the tagged guessing stage -/

/-- Primitive part of an active guess, after removing the adversary seed suffix. -/
structure ModLinkGuessJob where
  /-- Primitive parameter and encryption allocation. -/
  primitive : ModLeveledPrimitiveParameters
  /-- Saved link context after the two outer tags. -/
  saved : List Bool
  /-- Actual challenge ciphertext. -/
  challenge : List Bool
  /-- Seed prefix reserved for the encrypted-link splice. -/
  seed : List Bool

/-- Primitive parameters, saved word and challenge are framed, followed by the raw splice seed. -/
enc_structure encModLinkGuessJob : ModLinkGuessJob where
  primitive : encModLeveledPrimitiveParameters, saved : encBits, challenge : encBits, seed : encBits

namespace ModLinkGuessJob

/-- The replacement secret key is an all-zero word of the predecessor secret key's length. -/
@[expose] def replacement (ctx : Scheme.LinkState) : List Bool × List Bool :=
  (ctx.challengePk, List.replicate ctx.predecessor.2.length false)

/-- The chain passed to the adaptive game, including the challenge public key. -/
@[expose] def keys (ctx : Scheme.LinkState) : List (List Bool × List Bool) :=
  ctx.before ++ ctx.predecessor :: replacement ctx :: ctx.after

/-- The original splice and public-key list used in either encrypted-link world. -/
@[expose] def artifact (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (j : ModLinkGuessJob) : List (List Bool) × List (List (List Bool)) :=
  let ctx := Scheme.linkStateDecoder.decode j.saved
  ((keys ctx).map Prod.fst, Scheme.spliceEncryptedKeyLinkCoins evalE j.primitive.n
    j.primitive.encCoins j.primitive.capacity ctx.before ctx.predecessor (replacement ctx)
    ctx.after ctx.bitIndex j.challenge j.seed)

/-- The row traversal and the selected split row each retain their encryption clocks. -/
@[expose] def countBound (ctx : Scheme.LinkState) (W : ℕ) : ℕ :=
  (ctx.before.length + ctx.after.length + 2) * (W + 1) +
    (ctx.bitIndex + (ctx.predecessor.2.drop (ctx.bitIndex + 1)).length + 2)

/-- Native encryption arguments of the active splice, including the random slice for each
actual plaintext bit. The inserted challenge requires no encryption call. -/
@[expose] def encryptionCalls (j : ModLinkGuessJob) : List ((ℕ × List Bool × Bool) × List Bool) :=
  let ctx := Scheme.linkStateDecoder.decode j.saved
  spliceEncryptionCalls j.primitive.n j.primitive.encCoins j.primitive.capacity
    ctx.before ctx.predecessor (replacement ctx) ctx.after ctx.bitIndex j.seed

private theorem exists_artifact_time_bound :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
      ∀ (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ),
      ComputableInOWithOutput (fun p => evalE p.1 p.2) encBitEncryptionSeed encBits TE SE →
      ∀ R Q L W : ModLinkGuessJob → ℕ,
      (∀ j, ∀ k ∈ keys (Scheme.linkStateDecoder.decode j.saved), k.2.length ≤ W j) →
      (∀ j, ∀ call ∈ j.encryptionCalls, TE call ≤ R j) →
      (∀ j, ∀ call ∈ j.encryptionCalls, SE call ≤ Q j) →
      (∀ j, ∀ call ∈ j.encryptionCalls, (evalE call.1 call.2).length ≤ L j) →
      ComputableInOWithOutput (artifact evalE) encModLinkGuessJob encPublicKey
        (fun j => P (encModLinkGuessJob j).length * (L j + 1) +
          countBound (Scheme.linkStateDecoder.decode j.saved) (W j) * R j)
        (fun j => P (encModLinkGuessJob j).length * (L j + 1) + Q j) := by
  let ctx := fun j : ModLinkGuessJob => Scheme.linkStateDecoder.decode j.saved
  have hctx : ComputableInPolyTime ctx encModLinkGuessJob Scheme.encLinkState :=
    Scheme.linkStateDecoder.computableInPolyTime.comp (by realize_ppt)
  have hpublic : ComputableInPolyTime (fun j => (keys (ctx j)).map Prod.fst)
      encModLinkGuessJob (encList encBits) := by
    realize_ppt [keys, replacement]
  obtain ⟨P, hP, hsplice⟩ := exists_spliceEncryptedKeyLinkCoins_time_bound
    (n := fun j : ModLinkGuessJob => j.primitive.n) (width := fun j => j.primitive.encCoins)
    (capacity := fun j => j.primitive.capacity) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (cut := fun j => (ctx j).bitIndex) (before := fun j => (ctx j).before)
    (after := fun j => (ctx j).after) (predecessor := fun j => (ctx j).predecessor)
    (next := fun j => replacement (ctx j))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt [replacement]) (challenge := ModLinkGuessJob.challenge)
    (tape := ModLinkGuessJob.seed) (by realize_ppt) (by realize_ppt)
  obtain ⟨Ppub, hPpub, hpub⟩ := hpublic.exists_symmetric_computableInO
  refine ⟨fun x => P x + Ppub x, by fun_prop, ?_⟩
  intro evalE TE SE he R Q L W hw ht hs hl
  have h := hpub.prod (hsplice evalE TE SE he R Q L W hw ht hs hl)
  apply h.mono 1
  all_goals
    intro j
    have := Nat.le_mul_of_pos_right (Ppub (encModLinkGuessJob j).length)
      (Nat.add_pos_right (L j) zero_lt_one)
    dsimp only [artifact, countBound, ctx, Function.comp_apply] at *
    rw [Nat.add_mul (P _), one_mul]
    omega

/-- Largest charge on the bits and seeds used by this splice. -/
@[expose] def encryptionMax (F : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (j : ModLinkGuessJob) : ℕ := listMax F j.encryptionCalls

/-- Maximum secret width in the reconstructed key chain. -/
@[expose] def keyWidth (j : ModLinkGuessJob) : ℕ :=
  listMax (fun k => k.2.length) (keys (Scheme.linkStateDecoder.decode j.saved))

/-- On either supported encrypted-link world the reconstructed keys are bounded by genuine
key-generation support. The selected secret bit bounds the split traversal. -/
theorem supported_link_context (E : Scheme) (coins depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (j : ModLinkGuessJob) (pkBound : ℕ) (target : List Bool × List Bool)
    (choice : Encryption.ChoiceOut Bool)
    (hsaved : j.saved = choice.state)
    (hchoice : choice ∈ (ProbComp.eval ((E.modLinkAdversary coins depth capacity test).choose
      j.primitive.n target.1)).support)
    (htarget : target ∈ (ProbComp.eval (E.keyGen j.primitive.n)).support)
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen j.primitive.n)).support,
      key.1.length ≤ pkBound ∧ key.2.length ≤ capacity j.primitive.n)
    (henabled : (Scheme.linkStateDecoder.decode j.saved).active = true) :
    let ctx := Scheme.linkStateDecoder.decode j.saved
    let D := depth j.primitive.n
    let C := capacity j.primitive.n
    ctx.before.length + ctx.after.length + 1 = D ∧ ctx.bitIndex < ctx.predecessor.2.length ∧
      j.saved.length ≤ Scheme.linkStateLengthBound D C pkBound ∧
      (∀ k ∈ keys ctx, k.1.length ≤ pkBound ∧ k.2.length ≤ C) ∧
      j.keyWidth ≤ C ∧ countBound ctx j.keyWidth ≤ 8 * (D * C + 1) := by
  rcases E.modLinkAdversary_choose_support coins depth capacity test j.primitive.n target.1
      choice hchoice with rfl | ⟨before, pred, after, cut, hlen, hknown, hcap, hcut, rfl⟩
  · simp [hsaved, Scheme.rejectLinkChoice] at henabled
  simp only [hsaved, Scheme.linkStateDecoder_decode_active]
  have known k (hk : k ∈ before ++ pred :: after) := hkeys k (hknown k hk)
  have hpred := known pred (by simp)
  have bound (k) (hk : k ∈ keys ⟨true, before, pred, target.1, after, cut⟩) :
      k.1.length ≤ pkBound ∧ k.2.length ≤ capacity j.primitive.n := by
    simp only [keys, List.mem_append, List.mem_cons] at hk
    rcases hk with h | rfl | rfl | h
    · exact known _ (by simp [h])
    · exact hpred
    · exact ⟨(hkeys _ htarget).1, by simpa [replacement] using hpred.2⟩
    · exact known _ (by simp [h])
  have hw : j.keyWidth ≤ capacity j.primitive.n := by
    unfold keyWidth
    rw [hsaved]
    simp only [Scheme.linkStateDecoder_decode_active]
    exact listMax_le fun k hk => (bound k hk).2
  refine ⟨hlen, hcut, Scheme.length_activeLinkState_le _ _ _ _ _ _ _ _ hlen.le
    (fun k hk => known k (by simp [hk])) hpred (hkeys _ htarget).1
    (fun k hk => known k (by simp [hk])) hcap.le, bound, hw, ?_⟩
  have hprod := Nat.mul_le_mul (show before.length + after.length + 2 ≤ depth j.primitive.n + 1
    by omega) (Nat.add_le_add_right hw 1)
  rw [Nat.add_mul (depth j.primitive.n), Nat.mul_add (depth j.primitive.n),
    Nat.one_mul, Nat.mul_one] at hprod
  have := Nat.le_mul_of_pos_right (depth j.primitive.n) (by omega : 0 < capacity j.primitive.n)
  have := Nat.le_mul_of_pos_left (capacity j.primitive.n) (by omega : 0 < depth j.primitive.n)
  have := Nat.sub_le pred.2.length (cut + 1)
  have := hpred.2
  simp only [countBound, List.length_drop]
  omega

/-- On the exact splice prefix the replayed artifact comes from the actual splice distribution.
In particular both its encoding and its first public key satisfy the bounds required by the
two adaptive callback stages. -/
theorem artifact_size_of_exact_seed (E : Scheme)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (j : ModLinkGuessJob) (pkBound ctBound : ℕ)
    (hkeys : ∀ k ∈ keys (Scheme.linkStateDecoder.decode j.saved),
      k.1.length ≤ pkBound ∧ k.2.length ≤ j.primitive.capacity)
    (hcut : let ctx := Scheme.linkStateDecoder.decode j.saved
      ctx.bitIndex < ctx.predecessor.2.length)
    (hdepth : let ctx := Scheme.linkStateDecoder.decode j.saved
      ctx.before.length + ctx.after.length + 1 = j.primitive.depth)
    (hcipher : j.challenge.length ≤ ctBound)
    (hseed : j.seed.length = (j.primitive.depth * j.primitive.capacity - 1) * j.primitive.encCoins)
    (hencrypt : ∀ pk, pk.length ≤ pkBound → ∀ bit,
      ProbComp.eval (E.encrypt j.primitive.n pk bit) =
        (BitString.uniformList j.primitive.encCoins).map (evalE (j.primitive.n, pk, bit)) ∧
      ∀ ct ∈ (ProbComp.eval (E.encrypt j.primitive.n pk bit)).support, ct.length ≤ ctBound) :
    (encPublicKey (j.artifact evalE)).length ≤
        publicKeyLengthBound j.primitive.depth j.primitive.capacity pkBound ctBound ∧
      ((j.artifact evalE).1.getD 0 []).length ≤ pkBound := by
  let ctx := Scheme.linkStateDecoder.decode j.saved
  have law := E.eval_spliceEncryptedKeyLink_eq_map_coins evalE j.primitive.n j.primitive.encCoins
    j.primitive.capacity ctx.before ctx.predecessor (replacement ctx) ctx.after ctx.bitIndex
    j.challenge hcut (fun k hk => (hkeys k hk).2) (fun k hk b => (hencrypt _ (hkeys k hk).1 b).1)
  have hmem : (j.artifact evalE).2 ∈ (ProbComp.eval (E.spliceEncryptedKeyLink j.primitive.n
    ctx.before ctx.predecessor (replacement ctx) ctx.after ctx.bitIndex j.challenge)).support :=
    BitString.mem_support_of_uniformList_map law (by simpa only [ctx, hdepth] using hseed)
  constructor
  · rw [← hdepth]
    exact length_encPublicKey_support_splice_le hcut hkeys
      (fun k hk b => (hencrypt _ (hkeys k hk).1 b).2) hcipher hmem
  · change (((keys ctx).map Prod.fst).getD 0 []).length ≤ pkBound
    have hkeys' : ∀ k ∈ keys ctx, k.1.length ≤ pkBound ∧ k.2.length ≤ j.primitive.capacity := hkeys
    cases hbefore : ctx.before with
    | nil =>
      have h := (hkeys' ctx.predecessor (by simp [keys, hbefore])).1
      simpa [keys, hbefore] using h
    | cons k ks =>
      have h := (hkeys' k (by simp [keys, hbefore])).1
      simpa [keys, hbefore] using h

end ModLinkGuessJob

/-- The artifact and suffix supplied to the adaptive public-key game. -/
structure ModLeveledGuessTestInput where
  /-- Security parameter and structured public artifact `(publicKeys, encryptedLinks)`. -/
  instanceArg : ℕ × List (List Bool) × List (List (List Bool))
  /-- Bits allocated to the adaptive choice stage. -/
  chooseCoins : ℕ
  /-- Bits allocated to one bit encryption. -/
  encCoins : ℕ
  /-- Remaining raw adversary tape suffix. -/
  tape : List Bool

/-- Right-nested encoding of `(n, artifact)`, unary `chooseCoins` and `encCoins`, and raw `tape`. -/
enc_structure encModLeveledGuessTestInput : ModLeveledGuessTestInput where
  instanceArg : (encProd encUnary encPublicKey), chooseCoins : encUnary, encCoins : encUnary,
  tape : encBits

namespace ModLeveledGuessInput

/-- Only primitive parameters and the untagged saved link state enter the decoder's polynomial. -/
@[expose] def core (x : ModLeveledGuessInput) : ModLeveledPrimitiveParameters × List Bool :=
  (x.parameters.primitive, x.state.tail.tail)

/-- Enabled flag and encryption prefix length decoded from the saved link context. -/
@[expose] def spliceLayout (p : ModLeveledPrimitiveParameters × List Bool) : Bool × ℕ :=
  let (m, saved) := p
  let ctx := Scheme.linkStateDecoder.decode saved
  (ctx.active, ((ctx.before.length + ctx.after.length + 1) * m.capacity - 1) * m.encCoins)

/-- The splice consumes the designated prefix of the actual tape. -/
@[expose] def job (x : ModLeveledGuessInput) : ModLinkGuessJob :=
  ⟨x.parameters.primitive, x.state.tail.tail, x.challenge,
    x.tape.take (spliceLayout (core x)).2⟩

/-- Active-world input retains the adversary suffix after the actual splice. -/
@[expose] def testArg (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (x : ModLeveledGuessInput) : ModLeveledGuessTestInput :=
  ⟨(x.parameters.primitive.n, (job x).artifact evalE), x.parameters.chooseCoins,
    x.parameters.primitive.encCoins, x.tape.drop (spliceLayout (core x)).2⟩

/-- The zero-link branch sends only the designated guessing prefix to the adversary. -/
@[expose] def directArg (x : ModLeveledGuessInput) :=
  ((x.parameters.primitive.n, x.state.tail.tail, false :: x.challenge),
    x.tape.take x.parameters.guessCoins)

/-- Branch-sensitive resource bound. The decoder runs only on link tags, and each enabled
link charges the actual spliced artifact and the matching adaptive game. -/
@[expose] def cost (P : ℕ → ℕ) (A : ModLinkGuessJob → ℕ)
    (G : (ℕ × List Bool × List Bool) × List Bool → ℕ) (H : Bool → ModLeveledGuessTestInput → ℕ)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool) (x : ModLeveledGuessInput) : ℕ :=
  (encModLeveledGuessReplay x).length +
    if x.state.headD true then (if x.state.tail.headD true then 0 else G (directArg x))
    else P (encProd encModLeveledPrimitiveParameters encBits (core x)).length +
      if (spliceLayout (core x)).1 then A (job x) + H (x.state.tail.headD true) (testArg evalE x)
      else 0

private theorem exists_dispatch_time_bound :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
      ∀ (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
        (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
        (TA SA : ModLinkGuessJob → ℕ)
        (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
        (TH SH : Bool → ModLeveledGuessTestInput → ℕ),
      ComputableInOWithOutput
        (ModLinkGuessJob.artifact evalE) encModLinkGuessJob encPublicKey TA SA →
      ComputableInOWithOutput (fun p => evalGu p.1 p.2) encGuessCoinsInput encBool TG SG →
      (∀ bit, ComputableInOWithOutput (fun p : ModLeveledGuessTestInput =>
        publicKeyGameCoins evalCh evalE evalGu bit p.chooseCoins p.encCoins p.instanceArg p.tape)
        encModLeveledGuessTestInput encBool (TH bit) (SH bit)) →
      ComputableInOWithOutput (fun x : ModLeveledGuessInput =>
        x.parameters.guess evalCh evalE evalGu x.state x.challenge x.tape)
        encModLeveledGuessReplay encBool
        (cost P TA TG TH evalE) (cost P SA SG SH evalE) := by
  let coreEnc := encProd encModLeveledPrimitiveParameters encBits
  have hlayout : ComputableInPolyTime spliceLayout coreEnc (encProd encBool encUnary) := by
    realize_ppt [spliceLayout, coreEnc]
  obtain ⟨P, hP, hl'⟩ := hlayout.exists_symmetric_computableInO
  refine ⟨P, hP, ?_⟩
  intro evalCh evalE evalGu TA SA TG SG TH SH hart hg htest
  have hm := encModLeveledGuessReplay_parameters_inO
  have hp := encModLeveledGameParameters_primitive_inO.comp_linear hm
  have hn := encModLeveledPrimitiveParameters_n_inO.comp_linear hp
  have hqe := encModLeveledPrimitiveParameters_encCoins_inO.comp_linear hp
  have hch := encModLeveledGameParameters_chooseCoins_inO.comp_linear hm
  have hgu := encModLeveledGameParameters_guessCoins_inO.comp_linear hm
  have hhead := ComputableInOWithOutput.of_linear
    (ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) true)
  have htail :=
    ComputableInOWithOutput.of_linear (ComputableInDegree.tail (enc₁ := encBool) (enc := encBits))
  have hstate := encModLeveledGuessReplay_state_inO
  have hfirst := hhead.comp_linear hstate
  have htail1 := htail.comp_linear hstate
  have hsecond := hhead.comp_linear htail1
  have hsaved := htail.comp_linear htail1
  have hct := encModLeveledGuessReplay_challenge_inO
  have htape := encModLeveledGuessReplay_tape_inO
  have htake := ComputableInOWithOutput.of_linear ComputableInDegree.bitsTake
  have hdrop := ComputableInOWithOutput.of_linear ComputableInDegree.bitsDrop
  have hlc := hl'.comp (hp.prod hsaved)
  have hjob := encModLinkGuessJob_mk_inO hp hsaved hct (htake.comp_linear (htape.prod hlc.snd'))
  have harg := encModLeveledGuessTestInput_mk_inO (hn.prod (hart.comp hjob)) hch hqe
    (hdrop.comp_linear (htape.prod hlc.snd'))
  have htag :=
    (ComputableInOWithOutput.constZero (encMid := encBits) [false]).append (encOut := encBits)
    (g := fun x : ModLeveledGuessInput => false :: x.challenge) hct (fun _ => rfl)
  have hdirect := hg.comp ((hn.prod (hsaved.prod htag)).prod (htake.comp_linear (htape.prod hgu)))
  have hfalse := ComputableInOWithOutput.constZero
    (encIn := encModLeveledGuessReplay) (encMid := encBool) false
  have hlink (bit : Bool) := hlc.fst'.ite ((htest bit).comp harg) hfalse
  have hall := hfirst.ite (hsecond.ite hfalse hdirect) (hsecond.ite (hlink true) (hlink false))
  apply hall.mono 32 <;> rintro ⟨p, state, challenge, tape⟩ <;>
    dsimp only [Function.comp_apply, cost, core, job, testArg, directArg, coreEnc] <;>
    rcases Bool.eq_false_or_eq_true (state.headD true) with h₁ | h₁ <;>
    rcases Bool.eq_false_or_eq_true (state.tail.headD true) with h₂ | h₂ <;>
    rcases Bool.eq_false_or_eq_true (spliceLayout (p.primitive, state.tail.tail)).1 with h₃ | h₃ <;>
    simp only [h₁, h₂, h₃, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The three dependent callback arguments of the adaptive public-key test, in call order. -/
@[expose] def withTestArgs {α : Type*}
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (bit : Bool) (p : ModLeveledGuessTestInput)
    (use : ((ℕ × List Bool) × List Bool) → ((ℕ × List Bool × Bool) × List Bool) →
      ((ℕ × List Bool × List Bool) × List Bool) → α) : α :=
  let (n, artifact) := p.instanceArg
  let c := ((n, encPublicKey artifact), p.tape.take p.chooseCoins)
  let choice := evalCh c.1 c.2
  let rest := p.tape.drop p.chooseCoins
  let e := ((n, artifact.1.getD 0 [], if bit then choice.msg₁ else choice.msg₀),
    rest.take p.encCoins)
  let g := ((n, choice.state, false :: evalE e.1 e.2), rest.drop p.encCoins)
  use c e g

/-- Adaptive primitive, choice and guess clocks at the inputs actually evaluated in one
public-key test. -/
@[expose] def testCost (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (C : (ℕ × List Bool) × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (G : (ℕ × List Bool × List Bool) × List Bool → ℕ)
    (bit : Bool) (p : ModLeveledGuessTestInput) : ℕ :=
  withTestArgs evalCh evalE bit p fun c e g =>
    (encModLeveledGuessTestInput p).length + C c + E e + G g

/-- Time pays for the traversal; workspace only stores the largest individual primitive call. -/
@[expose] def artifactCost (time : Bool) (P : ℕ → ℕ)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (E : (ℕ × List Bool × Bool) × List Bool → ℕ) (j : ModLinkGuessJob) : ℕ :=
  P (encModLinkGuessJob j).length * (j.encryptionMax (fun p => (evalE p.1 p.2).length) + 1) +
    if time then ModLinkGuessJob.countBound (Scheme.linkStateDecoder.decode j.saved) j.keyWidth *
      j.encryptionMax E else j.encryptionMax E

/-- The original guess's native splice and adaptive test costs in either resource. -/
@[expose] noncomputable def componentCost (P D : ℕ → ℕ) (time : Bool)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (C : (ℕ × List Bool) × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (G : (ℕ × List Bool × List Bool) × List Bool → ℕ) (x : ModLeveledGuessInput) : ℕ :=
  cost D (artifactCost time P evalE E) G (testCost evalCh evalE C E G) evalE x

/-- The original tagged guessing stage has a native certificate from its three actual callbacks.
The fixed polynomials take only primitive data, and the actual tape and adversary state enter
the dispatch bound linearly. -/
theorem exists_guess_time_bound :
    ∃ P D : ℕ → ℕ, PolynomiallyBounded P ∧ PolynomiallyBounded D ∧
      ∀ (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
        (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
        (TC SC : (ℕ × List Bool) × List Bool → ℕ)
        (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
        (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ),
      ComputableInOWithOutput (fun p => evalCh p.1 p.2) encChooseCoinsInput
        (Encryption.encChoiceOut encBool) TC SC →
      ComputableInOWithOutput (fun p => evalE p.1 p.2) encBitEncryptionSeed encBits TE SE →
      ComputableInOWithOutput (fun p => evalGu p.1 p.2) encGuessCoinsInput encBool TG SG →
      ComputableInOWithOutput (fun x : ModLeveledGuessInput =>
        x.parameters.guess evalCh evalE evalGu x.state x.challenge x.tape)
        encModLeveledGuessReplay encBool
        (componentCost P D true evalCh evalE TC TE TG)
        (componentCost P D false evalCh evalE SC SE SG) := by
  obtain ⟨P, hP, ha⟩ := ModLinkGuessJob.exists_artifact_time_bound
  obtain ⟨D, hD, hd⟩ := exists_dispatch_time_bound
  refine ⟨P, D, hP, hD, ?_⟩
  intro evalCh evalE evalGu TC SC TE SE TG SG hc he hg
  refine hd evalCh evalE evalGu _ _ TG SG _ _ ?_ hg ?_
  · apply ha evalE TE SE he (ModLinkGuessJob.encryptionMax TE) (ModLinkGuessJob.encryptionMax SE)
      (ModLinkGuessJob.encryptionMax (fun p => (evalE p.1 p.2).length)) ModLinkGuessJob.keyWidth
    · exact fun _ _ hk => le_listMax (f := fun k : List Bool × List Bool => k.2.length) hk
    · exact fun _ _ h => le_listMax h
    · exact fun _ _ h => le_listMax h
    · exact fun _ _ h => le_listMax (f := fun x => (evalE x.1 x.2).length) h
  · intro bit
    exact (computableInO_publicKeyGameCoins evalCh evalE evalGu TC SC TE SE TG SG hc he hg
      bit).of_encIn_eq (encD := encModLeveledGuessTestInput)
      (fun p => (p.instanceArg, p.chooseCoins, p.encCoins, p.tape)) (fun _ => rfl)

/-! ## Supported resource bounds for modular guessing -/

/-- A numerical primitive envelope for the decoder, splice job and encoded public artifact.
Its inputs are the primitive parameters and the public-key and ciphertext length bounds. -/
@[expose] def primitiveSize (m : ModLeveledPrimitiveParameters) (pkBound ctBound : ℕ) : ℕ :=
  8 * ((encModLeveledPrimitiveParameters m).length + m.n + m.encCoins + ctBound +
    Scheme.rejectLinkState.length + Scheme.linkStateLengthBound m.depth m.capacity pkBound +
    publicKeyLengthBound m.depth m.capacity pkBound ctBound +
    m.depth * m.capacity * m.encCoins + 1)

private theorem length_raw_le (p : ModLeveledGameParameters) (state challenge tape : List Bool) :
    (encModLeveledGuessReplay ⟨p, state, challenge, tape⟩).length ≤
      16 * ((encModLeveledPrimitiveParameters p.primitive).length + p.chooseCoins + p.guessCoins +
        p.choiceBudget + state.length + challenge.length + tape.length + 1) := by
  enc_len [encModLeveledGuessReplay_apply, encModLeveledGuessReplayFields,
    encModLeveledGameParameters_apply, encModLeveledGameParametersFields]

private theorem length_core_le (x : ModLeveledGuessInput) (pkBound ctBound : ℕ)
    (hstate : x.state.tail.tail.length ≤ Scheme.rejectLinkState.length +
      Scheme.linkStateLengthBound x.parameters.primitive.depth x.parameters.primitive.capacity
        pkBound) :
    (encProd encModLeveledPrimitiveParameters encBits (core x)).length ≤
      primitiveSize x.parameters.primitive pkBound ctBound := by
  obtain ⟨p, state, ct, tape⟩ := x
  dsimp only at hstate
  enc_len [core, primitiveSize]

private theorem length_job_le (x : ModLeveledGuessInput) (pkBound ctBound : ℕ)
    (hstate : x.state.tail.tail.length ≤ Scheme.linkStateLengthBound x.parameters.primitive.depth
      x.parameters.primitive.capacity pkBound)
    (hchallenge : x.challenge.length ≤ ctBound)
    (hseed : (job x).seed.length ≤ x.parameters.primitive.depth * x.parameters.primitive.capacity *
      x.parameters.primitive.encCoins) :
    (encModLinkGuessJob (job x)).length ≤ primitiveSize x.parameters.primitive pkBound ctBound := by
  obtain ⟨p, state, ct, tape⟩ := x
  dsimp only at hstate hchallenge
  simp only [encModLinkGuessJob_apply, encModLinkGuessJobFields, length_encProd,
    encBits_apply, primitiveSize]
  change _ ≤ _ at hseed
  dsimp only [job] at hseed ⊢
  omega

private theorem length_test_le (p : ModLeveledGuessTestInput) (bound : ℕ)
    (hp : (encPublicKey p.instanceArg.2).length ≤ bound) :
    (encModLeveledGuessTestInput p).length ≤
      8 * (p.instanceArg.1 + bound + p.chooseCoins + p.encCoins + p.tape.length + 1) := by
  enc_len [encModLeveledGuessTestInput_apply, encModLeveledGuessTestInputFields]

/-- The adaptive test's callback clocks only see inputs that obey the actual allocation and
size hypotheses. Its raw encoding and the three scalar callback bounds suffice. -/
private theorem testCost_le (E : Scheme) (adv : Encryption.Adversary)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (TC : (ℕ × List Bool) × List Bool → ℕ) (TE : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (TG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
    (p : ModLeveledGuessTestInput) (bit : Bool) (qG pkBound ctBound pubBound V C K G : ℕ)
    (hpub : (encPublicKey p.instanceArg.2).length ≤ pubBound)
    (hfirst : (p.instanceArg.2.1.getD 0 []).length ≤ pkBound)
    (htape : p.tape.length = p.chooseCoins + p.encCoins + qG)
    (hchosen : ∀ artifact, (encPublicKey artifact).length ≤ pubBound →
      ProbComp.eval (adv.choose p.instanceArg.1 (encPublicKey artifact)) =
        (BitString.uniformList p.chooseCoins).map
          (evalCh (p.instanceArg.1, encPublicKey artifact)) ∧
      ∀ c ∈ (ProbComp.eval (adv.choose p.instanceArg.1 (encPublicKey artifact))).support,
        c.state.length ≤ V)
    (henc : ∀ pk, pk.length ≤ pkBound → ∀ b, ProbComp.eval (E.encrypt p.instanceArg.1 pk b) =
      (BitString.uniformList p.encCoins).map (evalE (p.instanceArg.1, pk, b)) ∧
      ∀ ct ∈ (ProbComp.eval (E.encrypt p.instanceArg.1 pk b)).support, ct.length ≤ ctBound)
    (hC : ∀ artifact, (encPublicKey artifact).length ≤ pubBound → ∀ s : List Bool,
      s.length = p.chooseCoins → TC ((p.instanceArg.1, encPublicKey artifact), s) ≤ C)
    (hK : ∀ pk, pk.length ≤ pkBound → ∀ b, ∀ s : List Bool,
      s.length = p.encCoins → TE ((p.instanceArg.1, pk, b), s) ≤ K)
    (hG : ∀ state ct : List Bool, state.length ≤ V → ct.length ≤ ctBound + 1 →
      ∀ s : List Bool, s.length = qG → TG ((p.instanceArg.1, state, ct), s) ≤ G) :
    testCost evalCh evalE TC TE TG bit p ≤ (encModLeveledGuessTestInput p).length + C + K + G := by
  let c := ((p.instanceArg.1, encPublicKey p.instanceArg.2), p.tape.take p.chooseCoins)
  let chosen := evalCh c.1 c.2
  let rest := p.tape.drop p.chooseCoins
  let b := if bit then chosen.msg₁ else chosen.msg₀
  let pk := p.instanceArg.2.1.getD 0 []
  have l₁ : c.2.length = p.chooseCoins := by
    simp only [c, List.length_take, htape]
    omega
  have l₂ : (rest.take p.encCoins).length = p.encCoins := by
    simp only [rest, List.length_take, List.length_drop, htape]
    omega
  have l₃ : (rest.drop p.encCoins).length = qG := by
    simp only [rest, List.length_drop, htape]
    omega
  have hc := hchosen p.instanceArg.2 hpub
  have he := henc pk hfirst b
  have hc' := BitString.mem_support_of_uniformList_map hc.1 l₁
  have he' := BitString.mem_support_of_uniformList_map he.1 l₂
  have choose := hC p.instanceArg.2 hpub c.2 l₁
  have encrypt := hK pk hfirst b _ l₂
  have guess := hG chosen.state (false :: evalE (p.instanceArg.1, pk, b) (rest.take p.encCoins))
    (hc.2 _ hc') (by simpa using Nat.succ_le_succ (he.2 _ he')) _ l₃
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left choose _) encrypt) guess

/-- Semantic component replay and output sizes, independent of native time and workspace. -/
structure ComponentLaws (E : Scheme) (adv : Encryption.Adversary)
    (m : ModLeveledPrimitiveParameters) (pkBound ctBound qCh V : ℕ)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool) : Prop where
  /-- Public and secret lengths of generated keys. -/
  keys : ∀ k ∈ (ProbComp.eval (E.keyGen m.n)).support,
    k.1.length ≤ pkBound ∧ k.2.length ≤ m.capacity
  /-- Exact bounded-key encryption replay and supported ciphertext length. -/
  encrypt : ∀ pk, pk.length ≤ pkBound → ∀ b, ProbComp.eval (E.encrypt m.n pk b) =
    (BitString.uniformList m.encCoins).map (evalE (m.n, pk, b)) ∧
    ∀ ct ∈ (ProbComp.eval (E.encrypt m.n pk b)).support, ct.length ≤ ctBound
  /-- Actual bounded-artifact choice replay and supported saved-state length. -/
  choose : ∀ artifact, (encPublicKey artifact).length ≤
    publicKeyLengthBound m.depth m.capacity pkBound ctBound →
    ProbComp.eval (adv.choose m.n (encPublicKey artifact)) =
      (BitString.uniformList qCh).map (evalCh (m.n, encPublicKey artifact)) ∧
    ∀ c ∈ (ProbComp.eval (adv.choose m.n (encPublicKey artifact))).support, c.state.length ≤ V

/-- Support and scalar costs of the three callbacks on their declared domains.
The key bound applies to actual generated keys and the choice bound to encoded bounded artifacts. -/
structure ComponentBounds (E : Scheme) (adv : Encryption.Adversary)
    (m : ModLeveledPrimitiveParameters) (pkBound ctBound qCh qGu V C K G : ℕ)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (TC : (ℕ × List Bool) × List Bool → ℕ) (TE : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (TG : (ℕ × List Bool × List Bool) × List Bool → ℕ) : Prop
    extends ComponentLaws E adv m pkBound ctBound qCh V evalCh evalE where
  /-- Choice resource at one allocated seed. -/
  choiceCost : ∀ artifact, (encPublicKey artifact).length ≤
    publicKeyLengthBound m.depth m.capacity pkBound ctBound → ∀ s : List Bool,
    s.length = qCh → TC ((m.n, encPublicKey artifact), s) ≤ C
  /-- Encryption resource at one allocated seed. -/
  encCost : ∀ pk, pk.length ≤ pkBound → ∀ b, ∀ s : List Bool, s.length = m.encCoins →
    TE ((m.n, pk, b), s) ≤ K
  /-- Guess resource at one allocated seed and bounded correlated arguments. -/
  guessCost : ∀ state ct : List Bool, state.length ≤ V → ct.length ≤ ctBound + 1 →
    ∀ s : List Bool, s.length = qGu → TG ((m.n, state, ct), s) ≤ G

private theorem encryptionMax_le {j : ModLinkGuessJob}
    {F : (ℕ × List Bool × Bool) × List Bool → ℕ} {bound : ℕ}
    (h : ∀ k ∈ ModLinkGuessJob.keys (Scheme.linkStateDecoder.decode j.saved), ∀ b,
      ∀ tape : List Bool, tape.length = j.primitive.encCoins →
      F ((j.primitive.n, k.1, b), tape) ≤ bound) : j.encryptionMax F ≤ bound := by
  apply listMax_le
  intro call hc
  obtain ⟨k, hk, b, seed, hs, rfl⟩ := spliceEncryptionCalls_input hc
  exact h k hk b seed hs

private theorem active_cost_le {E : Scheme} {adv : Encryption.Adversary}
    {m : ModLeveledPrimitiveParameters} {pkBound ctBound qCh qGu V C K G : ℕ}
    {evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
    {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {TC : (ℕ × List Bool) × List Bool → ℕ} {TE : (ℕ × List Bool × Bool) × List Bool → ℕ}
    {TG : (ℕ × List Bool × List Bool) × List Bool → ℕ}
    (h : ComponentBounds E adv m pkBound ctBound qCh qGu V C K G evalCh evalE TC TE TG)
    (time bit : Bool) (x : ModLeveledGuessInput) (hm : x.parameters.primitive = m)
    (hCh : x.parameters.chooseCoins = qCh) (hGu : x.parameters.guessCoins = qGu)
    (htape : x.tape.length = leveledGuessCoinBudget m.depth m.capacity m.encCoins qCh qGu)
    (hcipher : x.challenge.length ≤ ctBound)
    (hctx : let ctx := Scheme.linkStateDecoder.decode (job x).saved
      ctx.before.length + ctx.after.length + 1 = m.depth ∧
      ctx.bitIndex < ctx.predecessor.2.length ∧
      (job x).saved.length ≤ Scheme.linkStateLengthBound m.depth m.capacity pkBound ∧
      (∀ k ∈ ModLinkGuessJob.keys ctx, k.1.length ≤ pkBound ∧ k.2.length ≤ m.capacity) ∧
      (job x).keyWidth ≤ m.capacity ∧
      ModLinkGuessJob.countBound ctx (job x).keyWidth ≤ 8 * (m.depth * m.capacity + 1))
    (P : ℕ → ℕ) (pmax : ℕ) (hP : ∀ k ≤ primitiveSize m pkBound ctBound, P k ≤ pmax) :
    artifactCost time P evalE TE (job x) + testCost evalCh evalE TC TE TG bit (testArg evalE x) ≤
      pmax * (ctBound + 1) + (if time then 8 * (m.depth * m.capacity + 1) else 1) * K +
      8 * (primitiveSize m pkBound ctBound + qCh + x.tape.length + 1) + C + K + G := by
  subst hm hCh hGu
  let j := job x
  let a := testArg evalE x
  obtain ⟨hdepth, hcut, hsaved, hkeys, _, hcount⟩ := hctx
  have hln : (spliceLayout (core x)).2 =
      (x.parameters.primitive.depth * x.parameters.primitive.capacity - 1) *
        x.parameters.primitive.encCoins := by
    dsimp only [spliceLayout, core]
    rw [show (Scheme.linkStateDecoder.decode x.state.tail.tail).before.length +
      (Scheme.linkStateDecoder.decode x.state.tail.tail).after.length + 1 =
        x.parameters.primitive.depth from hdepth]
  have hpred := hkeys (Scheme.linkStateDecoder.decode (job x).saved).predecessor
    (by simp [ModLinkGuessJob.keys])
  have hsplit := leveledGuessCoinBudget_split (qE := x.parameters.primitive.encCoins)
    (qCh := x.parameters.chooseCoins) (qGu := x.parameters.guessCoins)
    (by omega : 0 < x.parameters.primitive.depth) (by omega : 0 < x.parameters.primitive.capacity)
  have hseed : j.seed.length =
      (x.parameters.primitive.depth * x.parameters.primitive.capacity - 1) *
        x.parameters.primitive.encCoins := by
    rw [show j.seed = x.tape.take (spliceLayout (core x)).2 from rfl, List.length_take, hln,
      htape, Nat.min_eq_left (by omega)]
  have hrem : a.tape.length =
      x.parameters.chooseCoins + x.parameters.primitive.encCoins + x.parameters.guessCoins := by
    rw [show a.tape = x.tape.drop (spliceLayout (core x)).2 from rfl, List.length_drop, hln, htape]
    omega
  have hout := j.artifact_size_of_exact_seed E evalE pkBound ctBound
    hkeys hcut hdepth hcipher hseed h.encrypt
  have htest := testCost_le E adv evalCh evalE TC TE TG a bit x.parameters.guessCoins pkBound
    ctBound _ V C K G hout.1 hout.2 hrem h.choose h.encrypt h.choiceCost h.encCost h.guessCost
  have hmax : j.encryptionMax TE ≤ K :=
    encryptionMax_le fun k hk b t ht => h.encCost k.1 (hkeys k hk).1 b t ht
  have hsize : j.encryptionMax (fun p => (evalE p.1 p.2).length) ≤ ctBound :=
    encryptionMax_le fun k hk b t ht =>
      (h.encrypt k.1 (hkeys k hk).1 b).2 _
        (BitString.mem_support_of_uniformList_map (h.encrypt k.1 (hkeys k hk).1 b).1 ht)
  have hp := Nat.mul_le_mul (hP _ (length_job_le x pkBound ctBound hsaved hcipher
    (hseed.le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))))) (Nat.add_le_add_right hsize 1)
  have hn := Nat.mul_le_mul (show (if time then ModLinkGuessJob.countBound
      (Scheme.linkStateDecoder.decode j.saved) j.keyWidth else 1) ≤ (if time then 8 *
        (x.parameters.primitive.depth * x.parameters.primitive.capacity + 1) else 1) by
      cases time <;> [exact le_rfl; exact hcount]) hmax
  have hlen' : (encModLeveledGuessTestInput a).length ≤
      8 * (primitiveSize x.parameters.primitive pkBound ctBound + x.parameters.chooseCoins +
        x.tape.length + 1) := (length_test_le a _ hout.1).trans (by
    dsimp only [a, testArg, j, job, primitiveSize] at hout ⊢
    rw [List.length_drop]
    omega)
  have hsum := Nat.add_le_add (Nat.add_le_add hp hn) htest
  cases time <;> simp only [artifactCost, Bool.false_eq_true, ↓reduceIte, one_mul] at hsum ⊢ <;>
    dsimp only [j, a] at hsum hlen' ⊢ <;> omega

private theorem length_guessReplay_le (m : ModLeveledPrimitiveParameters)
    (pkBound ctBound qCh qGu V : ℕ) (state challenge tape : List Bool)
    (hcipher : challenge.length ≤ ctBound)
    (htape : tape.length = leveledGuessCoinBudget m.depth m.capacity m.encCoins qCh qGu)
    (hstate : state.length ≤ primitiveSize m pkBound ctBound + V + 2) :
    (encModLeveledGuessReplay ⟨ModLeveledGameParameters.prepare m qCh qGu, state, challenge,
      tape⟩).length ≤
      128 * (primitiveSize m pkBound ctBound +
        modLeveledGameCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins qCh qGu +
        V + 1) := by
  let p := ModLeveledGameParameters.prepare m qCh qGu
  apply (length_raw_le p state challenge tape).trans
  change 16 * ((encModLeveledPrimitiveParameters m).length + qCh + qGu + p.choiceBudget +
    state.length + challenge.length + tape.length + 1) ≤ _
  dsimp only [p, ModLeveledGameParameters.prepare, modLeveledGameCoinBudget,
    leveledGuessCoinBudget, primitiveSize] at htape hstate ⊢
  omega

private theorem link_cost_le_of_supported {E : Scheme} {adv : Encryption.Adversary}
    {m : ModLeveledPrimitiveParameters} {pkBound ctBound qCh qGu V C K G : ℕ}
    {evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
    {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {TC : (ℕ × List Bool) × List Bool → ℕ} {TE : (ℕ × List Bool × Bool) × List Bool → ℕ}
    {TG : (ℕ × List Bool × List Bool) × List Bool → ℕ}
    (h : ComponentBounds E adv m pkBound ctBound qCh qGu V C K G evalCh evalE TC TE TG)
    (time bit : Bool) (P D : ℕ → ℕ) (pmax dmax : ℕ)
    (hP : ∀ k ≤ primitiveSize m pkBound ctBound, P k ≤ pmax)
    (hD : ∀ k ≤ primitiveSize m pkBound ctBound, D k ≤ dmax)
    (coins depth capacity : ℕ → ℕ) (hd : depth m.n = m.depth) (hc : capacity m.n = m.capacity)
    (target : List Bool × List Bool) (htarget : target ∈ (ProbComp.eval (E.keyGen m.n)).support)
    (c : Encryption.ChoiceOut Bool)
    (hs : c ∈ (ProbComp.eval ((E.modLinkAdversary coins depth capacity
      (publicKeyGame E adv bit)).choose m.n target.1)).support)
    (challenge tape : List Bool) (hcipher : challenge.length ≤ ctBound)
    (htape : tape.length = leveledGuessCoinBudget m.depth m.capacity m.encCoins qCh qGu) :
    let x : ModLeveledGuessInput :=
      ⟨ModLeveledGameParameters.prepare m qCh qGu, false :: bit :: c.state, challenge, tape⟩
    let B := modLeveledGameCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins qCh qGu
    cost D (artifactCost time P evalE TE) TG (testCost evalCh evalE TC TE TG) evalE x ≤
      256 * (pmax * (ctBound + 1) + dmax + primitiveSize m pkBound ctBound + B + V + C + G +
        (1 + if time then 8 * (m.depth * m.capacity + 1) else 1) * K + 1) := by
  intro x B
  let z := primitiveSize m pkBound ctBound
  have hB : qCh ≤ B ∧ tape.length ≤ B := by
    dsimp only [B, modLeveledGameCoinBudget, leveledGuessCoinBudget] at htape ⊢
    omega
  have hz : Scheme.rejectLinkState.length + Scheme.linkStateLengthBound m.depth m.capacity
      pkBound ≤ z := by
    dsimp only [z, primitiveSize]
    omega
  have hsp :
      (spliceLayout (core x)).1 = (Scheme.linkStateDecoder.decode (job x).saved).active := rfl
  by_cases ha : (Scheme.linkStateDecoder.decode (job x).saved).active = true
  · have facts := ModLinkGuessJob.supported_link_context E coins depth capacity
      (publicKeyGame E adv bit) (job x) pkBound target c rfl hs htarget
      (by dsimp only [x, job, ModLeveledGameParameters.prepare]; simpa only [hc] using h.keys) ha
    dsimp only [x, job, ModLeveledGameParameters.prepare] at facts
    simp only [hd, hc] at facts
    have hst : (false :: bit :: c.state).length ≤ z + V + 2 :=
      Nat.add_le_add_right
        (facts.2.2.1.trans (Nat.le_trans (Nat.le_add_left _ _) (hz.trans (Nat.le_add_right _ _)))) 2
    have raw' := length_guessReplay_le m pkBound ctBound qCh qGu V (false :: bit :: c.state)
      challenge tape hcipher htape hst
    have cd := hD _ (length_core_le x pkBound ctBound (facts.2.2.1.trans (Nat.le_add_left _ _)))
    have active := active_cost_le h time bit x rfl rfl rfl htape hcipher facts P pmax hP
    simp only [cost, hsp, ha, ite_true]
    simp only [x, List.headD_cons, List.tail_cons, Bool.false_eq_true, ite_false]
    rw [Nat.add_mul, one_mul]
    dsimp only [x, B, z] at hB raw' cd active ⊢
    omega
  · have rejected : c = Scheme.rejectLinkChoice := by
      rcases E.modLinkAdversary_choose_support coins depth capacity _ m.n target.1 c hs
        with rfl | ⟨_, _, _, _, _, _, _, _, rfl⟩
      · rfl
      · simp [x, job, Scheme.linkStateDecoder_decode_active] at ha
    have raw' := length_guessReplay_le m pkBound ctBound qCh qGu V (false :: bit :: c.state)
      challenge tape hcipher htape (Nat.add_le_add_right (rejected ▸
        Nat.le_trans (Nat.le_add_right _ _) (hz.trans (Nat.le_add_right _ _))) 2)
    have hcore : x.state.tail.tail.length ≤ Scheme.rejectLinkState.length +
        Scheme.linkStateLengthBound x.parameters.primitive.depth
          x.parameters.primitive.capacity pkBound := by
      simpa only [x, rejected, Scheme.rejectLinkChoice, List.tail_cons] using
        Nat.le_add_right Scheme.rejectLinkState.length _
    have cd := hD _ (length_core_le x pkBound ctBound hcore)
    simp only [cost, hsp, ha]
    simp only [x, List.headD_cons, Bool.false_eq_true, ite_false]
    dsimp only [x, B, z] at hB raw' cd ⊢
    omega

private theorem cost_le_of_supported {E : Scheme} {adv : Encryption.Adversary}
    {m : ModLeveledPrimitiveParameters} {pkBound ctBound qCh qGu V C K G : ℕ}
    {evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
    {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {TC : (ℕ × List Bool) × List Bool → ℕ} {TE : (ℕ × List Bool × Bool) × List Bool → ℕ}
    {TG : (ℕ × List Bool × List Bool) × List Bool → ℕ}
    (h : ComponentBounds E adv m pkBound ctBound qCh qGu V C K G evalCh evalE TC TE TG)
    (time : Bool) (P D : ℕ → ℕ) (pmax dmax : ℕ)
    (hP : ∀ k ≤ primitiveSize m pkBound ctBound, P k ≤ pmax)
    (hD : ∀ k ≤ primitiveSize m pkBound ctBound, D k ≤ dmax)
    (coins depth capacity : ℕ → ℕ) (hd : depth m.n = m.depth) (hc : capacity m.n = m.capacity)
    (target : List Bool × List Bool) (htarget : target ∈ (ProbComp.eval (E.keyGen m.n)).support)
    (choice : Encryption.ChoiceOut Bool)
    (hchoice : choice ∈ (ProbComp.eval ((modLeveledAdversary E coins depth capacity adv).choose
      m.n target.1)).support)
    (challenge tape : List Bool) (hcipher : challenge.length ≤ ctBound)
    (htape : tape.length = leveledGuessCoinBudget m.depth m.capacity m.encCoins qCh qGu) :
    let x : ModLeveledGuessInput :=
      ⟨ModLeveledGameParameters.prepare m qCh qGu, choice.state, challenge, tape⟩
    let B := modLeveledGameCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins qCh qGu
    cost D (artifactCost time P evalE TE) TG (testCost evalCh evalE TC TE TG) evalE x ≤
      256 * (pmax * (ctBound + 1) + dmax + primitiveSize m pkBound ctBound + B + V + C + G +
        (1 + if time then 8 * (m.depth * m.capacity + 1) else 1) * K + 1) := by
  have hce : qGu ≤ tape.length := by
    rw [htape]
    unfold leveledGuessCoinBudget
    omega
  rcases modLeveledAdversary_choose_support E adv coins depth capacity m.n target.1 choice hchoice
    with rfl | ⟨c, hs, hc'⟩ | ⟨c, hs, hc'⟩ | ⟨c, hs, hc'⟩
  · have hst : ([true, true] : List Bool).length ≤ primitiveSize m pkBound ctBound + V + 2 := by
      simp only [List.length_cons, List.length_nil]
      omega
    have l := length_guessReplay_le m pkBound ctBound qCh qGu V [true, true] challenge tape
      hcipher htape hst
    simp only [cost, rejectLeveledChoice, List.headD_cons, List.tail_cons, ite_true]
    omega
  · rw [congrArg Encryption.ChoiceOut.state hc']
    exact link_cost_le_of_supported h time false P D pmax dmax hP hD coins depth capacity hd hc
      target htarget c hs challenge tape hcipher htape
  · rw [congrArg Encryption.ChoiceOut.state hc']
    exact link_cost_le_of_supported h time true P D pmax dmax hP hD coins depth capacity hd hc
      target htarget c hs challenge tape hcipher htape
  · have ls := zeroLinkAdversary_choose_state_length_le E adv depth m.n m.capacity pkBound
      ctBound V target.1 (h.keys _ htarget).1 h.keys (fun pk hp b => (h.encrypt pk hp b).2)
      (by simpa only [hd] using fun a ha => (h.choose a ha).2) hs
    have hstate : choice.state = true :: false :: c.state := congrArg (·.state) hc'
    have hst : choice.state.length ≤ primitiveSize m pkBound ctBound + V + 2 := by
      rw [hstate]
      simp only [List.length_cons]
      omega
    have l := length_guessReplay_le m pkBound ctBound qCh qGu V choice.state challenge tape
      hcipher htape hst
    have direct := h.guessCost c.state (false :: challenge) ls
      (by simpa using Nat.succ_le_succ hcipher) (tape.take qGu) (by simp [hce])
    rw [hstate] at l ⊢
    simp only [cost, directArg, List.headD_cons, List.tail_cons, Bool.false_eq_true, ite_false,
      ite_true, ModLeveledGameParameters.prepare] at l ⊢
    omega

/-- Before choosing the adversary callbacks, choose a single polynomial in primitive data.
The remaining terms are linear in the complete tape allocation and saved-state bound. The
same supported result charges time by encryption multiplicity and workspace by a maximum. -/
theorem exists_supported_guess_envelope (P D : ℕ → ℕ)
    (hP : PolynomiallyBounded P) (hD : PolynomiallyBounded D) :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧ ∀ {E : Scheme} {adv : Encryption.Adversary}
    {m : ModLeveledPrimitiveParameters} {pkBound ctBound qCh qGu V C K G : ℕ}
    {evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
    {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {TC : (ℕ × List Bool) × List Bool → ℕ} {TE : (ℕ × List Bool × Bool) × List Bool → ℕ}
    {TG : (ℕ × List Bool × List Bool) × List Bool → ℕ}
    (_ : ComponentBounds E adv m pkBound ctBound qCh qGu V C K G evalCh evalE TC TE TG)
    (time : Bool)
    (coins depth capacity : ℕ → ℕ) (_ : depth m.n = m.depth) (_ : capacity m.n = m.capacity)
    (target : List Bool × List Bool) (_ : target ∈ (ProbComp.eval (E.keyGen m.n)).support)
    (choice : Encryption.ChoiceOut Bool)
    (_ : choice ∈ (ProbComp.eval ((modLeveledAdversary E coins depth capacity adv).choose
      m.n target.1)).support)
    (challenge tape : List Bool) (_ : challenge.length ≤ ctBound)
    (_ : tape.length = leveledGuessCoinBudget m.depth m.capacity m.encCoins qCh qGu),
    let x : ModLeveledGuessInput :=
      ⟨ModLeveledGameParameters.prepare m qCh qGu, choice.state, challenge, tape⟩
    let B := modLeveledGameCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins qCh qGu
    cost D (artifactCost time P evalE TE) TG (testCost evalCh evalE TC TE TG) evalE x ≤
      F (primitiveSize m pkBound ctBound) + 2304 * (B + V +
        if time then (m.depth * m.capacity + 1) * K + C + G else max K (max C G)) := by
  obtain ⟨qP, hqP⟩ := hP.exists_polynomial_le
  obtain ⟨qD, hqD⟩ := hD.exists_polynomial_le
  let F := fun z => 256 * (qP.eval z * (z + 1) + qD.eval z + z + 1)
  have hF : PolynomiallyBounded F := by
    dsimp only [F]
    fun_prop
  refine ⟨F, hF, ?_⟩
  intro E adv m pkBound ctBound qCh qGu V C K G evalCh evalE TC TE TG h time coins depth capacity
    hd' hc target htarget choice hchoice challenge tape hcipher htape
  let z := primitiveSize m pkBound ctBound
  have ho := cost_le_of_supported h time P D (qP.eval z) (qD.eval z)
    (fun i hi => (hqP i).2.trans (qP.monotone_eval hi))
    (fun i hi => (hqD i).2.trans (qD.monotone_eval hi))
    coins depth capacity hd' hc target htarget choice hchoice challenge tape hcipher htape
  apply ho.trans
  have he : ctBound ≤ z := by
    dsimp only [z, primitiveSize]
    omega
  have hm := Nat.mul_le_mul_left (qP.eval z) (Nat.add_le_add_right he 1)
  have h₁ : K ≤ max K (max C G) := le_max_left _ _
  have h₂ : C ≤ max K (max C G) := (le_max_left C G).trans (le_max_right _ _)
  have h₃ : G ≤ max K (max C G) := (le_max_right C G).trans (le_max_right _ _)
  have hk : K ≤ (m.depth * m.capacity + 1) * K := Nat.le_mul_of_pos_left _ (by omega)
  clear ho
  cases time
  · simp only [F, z, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    omega
  · simp only [F, z, ↓reduceIte] at hm ⊢
    rw [Nat.add_mul 1, one_mul, Nat.mul_assoc 8]
    omega

/-- A single monotone polynomial bounds the primitive arguments in terms of the sum of
primitive resource sizes, including an independent ciphertext length allowance. -/
theorem exists_primitiveSize_majorant :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧ Monotone F ∧
      ∀ (m : ModLeveledPrimitiveParameters) (K L : ℕ), primitiveSize m K L ≤
        F (m.n + m.depth + m.capacity + m.indexCoins + m.keyCoins + m.encCoins + K + L + 1) := by
  let F := fun s => 8 * ((3 * s + 5) + s + s + s + Scheme.rejectLinkState.length +
    Scheme.linkStateLengthBound (s + 1) s s + publicKeyLengthBound s s s s + s * s * s + 1)
  have hlink {d₁ d₂ c₁ c₂ k₁ k₂ : ℕ} (hd : d₁ - 1 ≤ d₂) (hc : c₁ ≤ c₂) (hk : k₁ ≤ k₂) :
      Scheme.linkStateLengthBound d₁ c₁ k₁ ≤ Scheme.linkStateLengthBound (d₂ + 1) c₂ k₂ := by
    dsimp only [Scheme.linkStateLengthBound]
    simp only [Nat.add_sub_cancel]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.mul_le_mul hd (by omega)) 1)) 3)
      (by omega)) (by omega)) hc
  refine ⟨F, ?_, ?_, ?_⟩
  · dsimp only [F, Scheme.linkStateLengthBound, publicKeyLengthBound]
    simp only [Nat.add_sub_cancel]
    fun_prop
  · exact fun i j hij => Nat.mul_le_mul_left 8 (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (by omega) (hlink (by omega) hij hij))
      (publicKeyLengthBound_mono hij hij hij hij)) (Nat.mul_le_mul (Nat.mul_le_mul hij hij) hij)) 1)
  · intro m K L
    let s := m.n + m.depth + m.capacity + m.indexCoins + m.keyCoins + m.encCoins + K + L + 1
    have hm : (encModLeveledPrimitiveParameters m).length ≤ 3 * s + 5 := by
      enc_len [encModLeveledPrimitiveParameters_apply, encModLeveledPrimitiveParametersFields, s]
    have := hlink (by omega : m.depth - 1 ≤ s) (by omega : m.capacity ≤ s) (by omega : K ≤ s)
    have := publicKeyLengthBound_mono (by omega : m.depth ≤ s) (by omega : m.capacity ≤ s)
      (by omega : K ≤ s) (by omega : L ≤ s)
    have := Nat.mul_le_mul (Nat.mul_le_mul (by omega : m.depth ≤ s) (by omega : m.capacity ≤ s))
      (by omega : m.encCoins ≤ s)
    change primitiveSize m K L ≤ F s
    dsimp only [primitiveSize, F]
    omega

end ModLeveledGuessInput

/-! ## Allocated scalar choice bound and whole-game replay -/

namespace ModLeveledGameParameters

private theorem length_choice_le (m : ModLeveledPrimitiveParameters) (qCh qGu K L : ℕ)
    (pk tape : List Bool) (hpk : pk.length ≤ K) (htape : tape.length ≤
      modLeveledChooseCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins qCh) :
    (encModLeveledChoiceReplay ⟨prepare m qCh qGu, pk, tape⟩).length ≤
      64 * (m.resourceSize K L + modLeveledGameCoinBudget m.indexCoins m.depth m.capacity
        m.keyCoins m.encCoins qCh qGu) := by
  have hm := m.length_le_resourceSize K L
  simp only [encModLeveledChoiceReplay_apply, encModLeveledChoiceReplayFields, length_encProd,
    encModLeveledGameParameters_apply, encModLeveledGameParametersFields, prepare, encUnary_apply,
    encBits_apply, List.length_replicate]
  unfold modLeveledGameCoinBudget leveledGuessCoinBudget modLeveledChooseCoinBudget
  unfold modLeveledChooseCoinBudget at htape
  dsimp only [ModLeveledPrimitiveParameters.resourceSize] at hm ⊢
  omega

/-- A single polynomial chosen before the primitive and adversary callbacks bounds the overhead of
every branch. Time counts the participating key and encryption invocations. Workspace uses their
largest clock together with the external choice workspace. -/
theorem exists_choiceCost_le_of_allocated (P Q R : ℕ → ℕ)
    (hP : PolynomiallyBounded P) (hmP : Monotone P)
    (hQ : PolynomiallyBounded Q) (hmQ : Monotone Q)
    (hR : PolynomiallyBounded R) (hmR : Monotone R) :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧ Monotone F ∧
      ∀ (m : ModLeveledPrimitiveParameters) (qCh qGu K L : ℕ)
        (E : Scheme) (evalK : ℕ → List Bool → List Bool × List Bool)
        (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (time : Bool) (HK : ℕ × List Bool → ℕ) (HE : (ℕ × List Bool × Bool) × List Bool → ℕ)
        (HC : (ℕ × List Bool) × List Bool → ℕ) (RK RE RC : ℕ)
        (target : List Bool × List Bool) (tape : List Bool),
      target ∈ (ProbComp.eval (E.keyGen m.n)).support →
      ProbComp.eval (E.keyGen m.n) = (BitString.uniformList m.keyCoins).map (evalK m.n) →
      (∀ k ∈ (ProbComp.eval (E.keyGen m.n)).support, k.1.length ≤ K ∧ k.2.length ≤ m.capacity) →
      (∀ pk : List Bool, pk.length ≤ K → ∀ bit, ProbComp.eval (E.encrypt m.n pk bit) =
        (BitString.uniformList m.encCoins).map (evalE (m.n, pk, bit)) ∧
        ∀ c ∈ (ProbComp.eval (E.encrypt m.n pk bit)).support, c.length ≤ L) →
      (∀ s : List Bool, s.length = m.keyCoins → HK (m.n, s) ≤ RK) →
      (∀ pk : List Bool, pk.length ≤ K → ∀ bit (s : List Bool), s.length = m.encCoins →
        HE ((m.n, pk, bit), s) ≤ RE) →
      (∀ artifact, (encPublicKey artifact).length ≤ publicKeyLengthBound m.depth m.capacity K L →
        ∀ s : List Bool, s.length = qCh → HC ((m.n, encPublicKey artifact), s) ≤ RC) →
      tape.length = modLeveledChooseCoinBudget m.indexCoins m.depth m.capacity m.keyCoins
        m.encCoins qCh →
      let B := modLeveledGameCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins
        qCh qGu
      choiceCost P Q R time evalK evalE HK HE HC ⟨prepare m qCh qGu, target.1, tape⟩ ≤
        256 * (F (m.resourceSize K L) + B + if time then (m.depth + 1) * RK +
          (m.depth * m.capacity + 1) * RE + RC else max RK (max RE RC)) := by
  let F := fun s : ℕ => s + P (32 * s) + Q (32 * (s + 1) ^ 2) + R (100 * s ^ 3)
  have hF : PolynomiallyBounded F := by
    dsimp only [F]
    fun_prop
  have hmono : Monotone F := fun u v huv =>
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add huv (hmP (Nat.mul_le_mul_left 32 huv)))
      (hmQ (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (Nat.add_le_add_right huv 1) 2))))
      (hmR (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left huv 3)))
  refine ⟨F, hF, hmono, ?_⟩
  intro m qCh qGu K L E evalK evalE time HK HE HC RK RE RC target tape
    htarget hkey hkeys henc hK hE hC hlen
  let p := prepare m qCh qGu
  let x : ChoiceInput := ⟨p, target.1, tape⟩
  have hraw := length_choice_le m qCh qGu K L _ _ (hkeys target htarget).1 hlen.le
  have hsel := hmP (length_selectorInput_le x K L)
  dsimp only [choiceCost, choiceBranchCost]
  by_cases ht : (selectorTag (selectorInput x)).1 = true
  · rw [ite_eq_left ht]
    split
    · dsimp only [F, x, p, prepare] at hraw hsel ⊢
      omega
    · have hpay : (zeroInput x).tape.length = m.zeroLinkPrefix + p.chooseCoins := by
        simp only [zeroInput, x, List.length_drop, hlen, modLeveledChooseCoinBudget,
          ModLeveledPrimitiveParameters.zeroLinkPrefix, p, prepare]
        omega
      have hrawZ := length_choice_le m qCh qGu K L target.1 (zeroInput x).tape
        (hkeys target htarget).1 (by
          simp only [zeroInput, x, List.length_drop, hlen, modLeveledChooseCoinBudget, p, prepare]
          omega)
      obtain ⟨hzsize, harg, hsuf, hmax⟩ := p.zeroChoice_bounds_of_allocated E evalK evalE K L
        target (zeroInput x).tape htarget hkey hkeys henc hpay
      have hzpoly : R ((p.zeroChoiceJob target.1 (zeroInput x).tape).zeroSize evalK evalE) ≤
          R (100 * (m.resourceSize K L) ^ 3) := hmR (by
        convert hzsize using 3
        dsimp only [ModLeveledPrimitiveParameters.resourceSize, p, prepare]
        omega)
      have hzk := (p.zeroChoiceJob target.1 (zeroInput x).tape).zeroKeyMax_le HK hK
      obtain ⟨hze, hzec⟩ := hmax HE RE hE
      have hzc : HC (p.zeroChoiceArg evalK evalE target.1 (zeroInput x).tape) ≤ RC :=
        hC _ harg _ hsuf
      clear htarget hkey hkeys henc hK hE hC hlen hpay hzsize harg hsuf hmax ht
      cases time
      · have hmax' := max_le_max hzk (max_le_max hze hzc)
        clear hzk hze hzc
        simp only [Bool.false_eq_true, ↓reduceIte, F, x, p, prepare, zeroInput, zeroChoiceJob]
          at hraw hrawZ hsel hzpoly hmax' ⊢
        omega
      · have hk := Nat.mul_le_mul_left (m.depth + 1) hzk
        simp only [↓reduceIte, F, x, p, prepare, zeroInput, zeroChoiceJob]
          at hraw hrawZ hsel hzpoly hzec hk hzc ⊢
        rw [Nat.add_mul (m.depth * m.capacity) 1 RE, one_mul]
        rw [Nat.mul_assoc 4 m.depth, Nat.mul_assoc 4] at hzec
        omega
  · rw [ite_eq_right ht]
    have hD := (positive_of_selectorTag (Bool.eq_false_of_not_eq_true ht)).1
    have hlenBound : 3 * m.indexCoins + m.depth * m.keyCoins ≤ tape.length := by
      unfold modLeveledChooseCoinBudget at hlen
      omega
    obtain ⟨hl, hk, hsize⟩ := linkJob_bounds_of_allocated x K L evalK HK RK hD
      (hkeys target htarget).1 hlenBound
      fun s hs => ⟨(hkeys _ (BitString.mem_support_of_uniformList_map hkey hs)).1,
        (hkeys _ (BitString.mem_support_of_uniformList_map hkey hs)).2, hK _ hs⟩
    have hq := hmQ hsize
    cases time
    · simp only [Bool.false_eq_true, ite_false, one_mul, F, x, p, prepare, linkJob]
        at hraw hsel hq hk ⊢
      omega
    · have hm := Nat.mul_le_mul_left (m.depth + 1) hk
      change _ + _ + (_ + ((linkJob x).linkSeeds.length + 1) * _) ≤ _
      rw [hl]
      simp only [ite_true, F, x, p, prepare, linkJob] at hraw hsel hq hm ⊢
      omega

/-- The argument of each stage of the original game, retaining the selected bit, saved
state and the ciphertext generated from that bit and its reserved random slice. -/
@[expose] def withReplayArgs {α : Type*}
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (world : Bool) (x : ModLeveledGameParameters × List Bool)
    (use : (ℕ × List Bool) → ChoiceInput → ((ℕ × List Bool × Bool) × List Bool) →
      ModLeveledGuessInput → α) : α :=
  let m := x.1.primitive
  let target := evalK m.n (x.2.take m.keyCoins)
  let rem := x.2.drop m.keyCoins
  let choiceArg : ChoiceInput := ⟨x.1, target.1, rem.take x.1.choiceBudget⟩
  let choice := x.1.choose evalK evalE evalCh target.1 (rem.take x.1.choiceBudget)
  let rest := rem.drop x.1.choiceBudget
  let msg := if world then choice.msg₁ else choice.msg₀
  let encArg := ((m.n, target.1, msg), rest.take m.encCoins)
  let challenge := evalE encArg.1 encArg.2
  use (m.n, x.2.take m.keyCoins) choiceArg encArg
    ⟨x.1, choice.state, challenge, rest.drop m.encCoins⟩

/-- One resource of the outer game, following its actual sequence of component arguments. -/
@[expose] def replayCost
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (K : ℕ × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (C : ChoiceInput → ℕ) (G : ModLeveledGuessInput → ℕ) (world : Bool)
    (x : ModLeveledGameParameters × List Bool) : ℕ :=
  withReplayArgs evalK evalE evalCh world x fun k c e g =>
    (encModLeveledReplay x).length + K k + C c + E e + G g

/-- A single native raw replay implements the original modular game from the four component
implementations alone. All five polynomial overheads precede the component implementations,
their clocks, and both adversary coin allocations. -/
theorem exists_replayCost :
    ∃ P Q R U W : ℕ → ℕ, PolynomiallyBounded P ∧ Monotone P ∧ PolynomiallyBounded Q ∧
      Monotone Q ∧ PolynomiallyBounded R ∧ Monotone R ∧ PolynomiallyBounded U ∧
      PolynomiallyBounded W ∧
    ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
      (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (TC SC : (ℕ × List Bool) × List Bool → ℕ)
      (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ),
    ComputableInOWithOutput (fun a => evalK a.1 a.2) (encProd encUnary encBits)
      (encProd encBits encBits)
      TK SK →
    ComputableInOWithOutput (fun a => evalE a.1 a.2) encBitEncryptionSeed encBits TE SE →
    ComputableInOWithOutput (fun a => evalCh a.1 a.2) encChooseCoinsInput
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInOWithOutput (fun a => evalGu a.1 a.2) encGuessCoinsInput encBool TG SG →
    ∀ world, ComputableInOWithOutput (fun x : ModLeveledGameParameters × List Bool =>
      x.1.replay evalK evalE evalCh evalGu world x.2) encModLeveledReplay encBool
      (replayCost evalK evalE evalCh TK TE (choiceCost P Q R true evalK evalE TK TE TC)
        (ModLeveledGuessInput.componentCost U W true evalCh evalE TC TE TG) world)
      (replayCost evalK evalE evalCh SK SE (choiceCost P Q R false evalK evalE SK SE SC)
        (ModLeveledGuessInput.componentCost U W false evalCh evalE SC SE SG) world) := by
  obtain ⟨P, Q, R, hP, hmP, hQ, hmQ, hR, hmR, hc⟩ := exists_choiceCost
  obtain ⟨U, W, hU, hW, hg⟩ := ModLeveledGuessInput.exists_guess_time_bound
  refine ⟨P, Q, R, U, W, hP, hmP, hQ, hmQ, hR, hmR, hU, hW, ?_⟩
  intro evalK evalE evalCh evalGu TK SK TE SE TC SC TG SG hK hE hC hG world
  exact computableInO_replay hK hE (hc evalK evalE evalCh TK SK TE SE TC SC hK hE hC)
    (hg evalCh evalE evalGu TC SC TE SE TG SG hC hE hG) world

/-- The numerical sum of participating component clocks for time, or their peak for workspace. -/
@[expose] def componentBound (time : Bool) (depth capacity key encrypt choose guess : ℕ) : ℕ :=
  if time then (depth + 1) * key + (depth * capacity + 1) * encrypt + choose + guess
  else max key (max encrypt (max choose guess))

/-- On a fully allocated tape the native stage clocks need only be bounded on reachable choice
and guess inputs. In particular the latter sees a supported choice and a ciphertext encrypted
under the same target key and selected plaintext bit. -/
theorem replayCost_le_of_supported (E : Scheme) (adv : Encryption.Adversary)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (i D C qK qE qCh qGu : ℕ → ℕ) (world : Bool) (n K L bound kc kg : ℕ)
    (rk : ℕ × List Bool → ℕ) (re : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (rc : ChoiceInput → ℕ) (rg : ModLeveledGuessInput → ℕ)
    (hkey : ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n))
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
      key.1.length ≤ K ∧ key.2.length ≤ C n)
    (hencrypt : ∀ pk, pk.length ≤ K → ∀ b, ProbComp.eval (E.encrypt n pk b) =
      (BitString.uniformList (qE n)).map (evalE (n, pk, b)) ∧
      ∀ ct ∈ (ProbComp.eval (E.encrypt n pk b)).support, ct.length ≤ L)
    (hchoose : ∀ art, (encPublicKey art).length ≤ publicKeyLengthBound (D n) (C n) K L →
      ProbComp.eval (adv.choose n (encPublicKey art)) =
        (BitString.uniformList (qCh n)).map (evalCh (n, encPublicKey art)))
    (tape : List Bool) (hlen : tape.length = modLeveledGameCoinBudget (i n) (D n) (C n)
      (qK n) (qE n) (qCh n) (qGu n)) :
    let m : ModLeveledPrimitiveParameters := ⟨n, i n, D n, C n, qK n, qE n⟩
    let p := prepare m (qCh n) (qGu n)
    m.resourceSize K L + tape.length ≤ bound →
    (∀ seed : List Bool, seed.length = qK n → rk (n, seed) ≤ bound) →
    (∀ pk : List Bool, pk.length ≤ K → ∀ b (seed : List Bool), seed.length = qE n →
      re ((n, pk, b), seed) ≤ bound) →
    (∀ target ∈ (ProbComp.eval (E.keyGen n)).support, ∀ seed : List Bool,
      seed.length = p.choiceBudget → rc ⟨p, target.1, seed⟩ ≤ kc * (bound + 1)) →
    (∀ target ∈ (ProbComp.eval (E.keyGen n)).support, ∀ chosen ∈ (ProbComp.eval
      ((modLeveledAdversary E i D C adv).choose n target.1)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n target.1
        (if world then chosen.msg₁ else chosen.msg₀))).support,
      ∀ seed : List Bool, seed.length = leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n) →
        rg ⟨p, chosen.state, ct, seed⟩ ≤ kg * (bound + 1)) →
    replayCost evalK evalE evalCh rk re rc rg world (p, tape) ≤ (66 + kc + kg) * (bound + 1) := by
  intro m p hsize hK hE hC hG
  have headroom := (length_replay_le m (qCh n) (qGu n) K L tape hlen).trans
    (Nat.mul_le_mul_left 64 hsize)
  obtain ⟨lK, lC, lE, lG⟩ := modLeveledGameCoins_slice_lengths (i n) (D n) (C n)
    (qK n) (qE n) (qCh n) (qGu n) tape hlen
  obtain ⟨sK, sC, sE⟩ := modLeveledGameCoins_intermediate_support E adv evalK evalE evalCh
    i D C qK qE qCh qGu world n K hkey hkeys hencrypt hchoose tape hlen
  let target := evalK n (tape.take (qK n))
  let ctape := (tape.drop (qK n)).take p.choiceBudget
  let choice := p.choose evalK evalE evalCh target.1 ctape
  let b := if world then choice.msg₁ else choice.msg₀
  let ct := evalE (n, target.1, b) (((tape.drop (qK n)).drop p.choiceBudget).take (qE n))
  have := hK _ lK
  have := hC target sK ctape lC
  have := hE target.1 (hkeys target sK).1 b _ lE
  have := hG target sK choice sC ct sE _ lG
  dsimp only [replayCost, withReplayArgs, target, ctape, choice, b, ct, p, prepare, m] at *
  simp only [Nat.add_mul]
  omega

end ModLeveledGameParameters

end Cslib.Crypto.Homomorphic.Leveled
