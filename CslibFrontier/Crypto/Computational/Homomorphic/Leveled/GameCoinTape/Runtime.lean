/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.GuessBounds
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Participating calls, fair-coin laws, and finite machines for the modular leveled game

This module brings together the transcript-level call interface, adaptive fair-coin coupling,
output-length congruence, native replay bounds, and finite paid machine realizations for the
complete modular leveled encryption game:

* `GameCall` and `ModLeveledGameParameters.replayCalls` record the exact native component inputs
  executed along a single replay tape, together with finite per-component peak ceilings
  (`peakCharge`).
* `eval_game_eq_map_of_participating` couples the probabilistic game to the uniform coin tape
  using sampler laws only at participating calls.
* `exists_modLeveledGame_replay_bound` and `exists_modLeveledGame_replay_bound_of_bounded_domains`
  bound native replay time and independent workspace with a single primitive preprocessing
  polynomial preceding all callbacks and allocations.
* `exists_modLeveledGameMachine_of_component_clocks` and
  `exists_modLeveledGameMachine_of_bounded_domains` realize both challenge worlds with a shared
  finite preparer and per-world finite replay machines.

These are original native execution bounds for the library reduction. Relating their parameters
to the input length and depth of [Gentry2009], Theorem 4, remains open.

## Main definitions

* `Cslib.Crypto.Homomorphic.Leveled.GameCall`: tagged native component call record.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.replayCalls`: ordered list of all
  native component calls on a replay tape.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.peakCharge`: finite scalar ceiling
  across both worlds and all allocated tapes.
* `Cslib.Crypto.Homomorphic.Leveled.GameCall.samplerLaw` and
  `Cslib.Crypto.Homomorphic.Leveled.GameCall.outputBound`: per-call sampler identity and
  output-length bounds.
* `Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters.allocatedCost`: native cost formula
  at a fixed parameter.

## Main results

* `Cslib.Crypto.Homomorphic.Leveled.eval_game_eq_map_of_participating`: participating-call
  fair-coin coupling of the modular leveled game.
* `Cslib.Crypto.Homomorphic.Leveled.exists_modLeveledGame_replay_bound` and
  `Cslib.Crypto.Homomorphic.Leveled.exists_modLeveledGame_replay_bound_of_bounded_domains`:
  native replay time and workspace bounds.
* `Cslib.Crypto.Homomorphic.Leveled.exists_modLeveledGameMachine_of_component_clocks` and
  `Cslib.Crypto.Homomorphic.Leveled.exists_modLeveledGameMachine_of_bounded_domains`:
  uniform finite-machine realizations of the modular leveled game.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM ModLeveledGameParameters
open ModLeveledAllocatedTape (toReplay)

/-! ## Component calls and finite peak ceilings -/

/-- A native component input occurring in the original leveled game replay. -/
inductive GameCall where
  /-- Security parameter and key-generation seed. -/
  | key (arg : ℕ × List Bool)
  /-- Security parameter, public key, actual plaintext bit and its encryption seed. -/
  | encrypt (arg : (ℕ × List Bool × Bool) × List Bool)
  /-- Security parameter, serialized public artifact and external choice seed. -/
  | choose (arg : (ℕ × List Bool) × List Bool)
  /-- Security parameter, saved state, tagged ciphertext and external guessing seed. -/
  | guess (arg : (ℕ × List Bool × List Bool) × List Bool)
  deriving DecidableEq

/-- Evaluate the corresponding supplied component resource on its complete native input. -/
@[expose] def GameCall.charge
    (K : ℕ × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (C : (ℕ × List Bool) × List Bool → ℕ) (G : (ℕ × List Bool × List Bool) × List Bool → ℕ) :
    GameCall → ℕ
  | .key a => K a
  | .encrypt a => E a
  | .choose a => C a
  | .guess a => G a

/-- Select the scalar ceiling for this component of the game. -/
@[expose] def GameCall.ceiling (key encrypt choose guess : ℕ) : GameCall → ℕ :=
  GameCall.charge (fun _ => key) (fun _ => encrypt) (fun _ => choose) (fun _ => guess)

section Calls

variable (evalK : ℕ → List Bool → List Bool × List Bool)
  (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
  (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)

/-- Participating calls of a modular choice, in the order of the selected branch. -/
@[expose] def ModLeveledGameParameters.choiceCalls (x : ChoiceInput) : List GameCall :=
  let tag := selectorTag (selectorInput x)
  if tag.1 then
    if tag.2 then [] else
      let z := zeroInput x
      let j := z.parameters.zeroChoiceJob z.targetKey z.tape
      j.zeroKeySeeds.map (fun t => GameCall.key (j.primitive.n, t)) ++
        (j.zeroEncryptionCalls (j.zeroKeys evalK)).map GameCall.encrypt ++
        [GameCall.choose (z.parameters.zeroChoiceArg evalK evalE z.targetKey z.tape)]
  else
    let j := linkJob x
    j.linkSeeds.map fun t => GameCall.key (j.primitive.n, t)

/-- Participating calls after decoding the original saved tags, including the selected external
guess and any native encryptions used to assemble its spliced public artifact. -/
@[expose] def ModLeveledGuessInput.guessCalls (x : ModLeveledGuessInput) : List GameCall :=
  if x.state.headD true then
    if x.state.tail.headD true then [] else [GameCall.guess (directArg x)]
  else if (spliceLayout (core x)).1 then
    (job x).encryptionCalls.map GameCall.encrypt ++
      withTestArgs evalCh evalE (x.state.tail.headD true) (testArg evalE x)
        fun c e g => [GameCall.choose c, GameCall.encrypt e, GameCall.guess g]
  else []

/-- Every native callback argument of a single complete replay. The outer encryption uses the
selected message and the final stage receives its ciphertext and the same choice's saved state. -/
@[expose] def ModLeveledGameParameters.replayCalls (world : Bool)
    (x : ModLeveledGameParameters × List Bool) : List GameCall :=
  withReplayArgs evalK evalE evalCh world x fun k c e g =>
    .key k :: (choiceCalls evalK evalE c ++
      .encrypt e :: ModLeveledGuessInput.guessCalls evalE evalCh g)

/-- Maximum charge over both worlds and every tape of the specified width. The machine does
not enumerate these tapes. This finite maximum supplies a scalar ceiling for the proof. -/
@[expose] def ModLeveledGameParameters.peakCharge (p : ModLeveledGameParameters) (width : ℕ)
    (charge : GameCall → ℕ) : ℕ :=
  listMax (fun tape => max (listMax charge (replayCalls evalK evalE evalCh false (p, tape)))
    (listMax charge (replayCalls evalK evalE evalCh true (p, tape)))) (BitString.enumList width)

/-- The peak charge is the least ceiling for that component on the specified tape width. -/
theorem ModLeveledGameParameters.peakCharge_le_iff (p : ModLeveledGameParameters) (width : ℕ)
    (charge : GameCall → ℕ) (b : ℕ) :
    peakCharge evalK evalE evalCh p width charge ≤ b ↔
      ∀ world (tape : List Bool), tape.length = width →
        ∀ c ∈ replayCalls evalK evalE evalCh world (p, tape), charge c ≤ b := by
  constructor
  · intro h world tape ht c hc
    have hs := (le_listMax (f := fun bits => max
      (listMax charge (replayCalls evalK evalE evalCh false (p, bits)))
      (listMax charge (replayCalls evalK evalE evalCh true (p, bits))))
      (BitString.mem_enumList.mpr ht)).trans h
    cases world
    · exact (le_listMax hc).trans ((le_max_left _ _).trans hs)
    · exact (le_listMax hc).trans ((le_max_right _ _).trans hs)
  · intro h
    exact listMax_le fun tape ht => max_le
      (listMax_le (h false tape (BitString.mem_enumList.mp ht)))
      (listMax_le (h true tape (BitString.mem_enumList.mp ht)))

/-- Every supplied native resource has four finite scalar ceilings on an allocated run.
Taking the peak separately for each component removes the need to postulate scalar bounds. -/
theorem ModLeveledGameParameters.charge_le_participating_peaks
    (p : ModLeveledGameParameters) (width : ℕ)
    (K : ℕ × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (C : (ℕ × List Bool) × List Bool → ℕ) (G : (ℕ × List Bool × List Bool) × List Bool → ℕ)
    (world : Bool) (tape : List Bool) (ht : tape.length = width) :
    let peak := peakCharge evalK evalE evalCh p width
    ∀ c ∈ replayCalls evalK evalE evalCh world (p, tape), GameCall.charge K E C G c ≤
      GameCall.ceiling (peak (GameCall.charge K 0 0 0)) (peak (GameCall.charge 0 E 0 0))
        (peak (GameCall.charge 0 0 C 0)) (peak (GameCall.charge 0 0 0 G)) c := by
  intro peak c hc
  have bound (resource : GameCall → ℕ) : resource c ≤ peak resource :=
    (peakCharge_le_iff evalK evalE evalCh p width resource _).mp le_rfl world tape ht c hc
  cases c
  · exact bound (GameCall.charge K 0 0 0)
  · exact bound (GameCall.charge 0 E 0 0)
  · exact bound (GameCall.charge 0 0 C 0)
  · exact bound (GameCall.charge 0 0 0 G)

/-- Every external guess in the original game receives a false-prefixed challenge. This holds
for both signed link games, the direct fallback, and arbitrary raw input lengths. -/
theorem ModLeveledGameParameters.guess_tag_of_mem_replayCalls (world : Bool)
    (x : ModLeveledGameParameters × List Bool) {arg}
    (h : GameCall.guess arg ∈ replayCalls evalK evalE evalCh world x) :
    let ((_, _, challenge), _) := arg
    ∃ ct, challenge = false :: ct := by
  let valid : GameCall → Prop := fun
    | .guess ((_, _, ct), _) => ∃ tail, ct = false :: tail
    | _ => True
  have choice (a : ChoiceInput) : ∀ c ∈ choiceCalls evalK evalE a, valid c := by
    cases h1 : (selectorTag (selectorInput a)).1 <;>
      cases h2 : (selectorTag (selectorInput a)).2 <;>
      simp only [choiceCalls, h1, h2, Bool.false_eq_true, ↓reduceIte, List.forall_mem_append,
        List.forall_mem_map, List.forall_mem_singleton, List.not_mem_nil, IsEmpty.forall_iff,
        valid, implies_true, and_self]
  have guess (a : ModLeveledGuessInput) : ∀ c ∈ ModLeveledGuessInput.guessCalls evalE evalCh a,
      valid c := by
    cases h1 : a.state.headD true
    · cases h2 : (ModLeveledGuessInput.spliceLayout (ModLeveledGuessInput.core a)).1 <;>
        simp only [ModLeveledGuessInput.guessCalls, h1, h2, Bool.false_eq_true, ↓reduceIte,
          ModLeveledGuessInput.withTestArgs, List.forall_mem_append, List.forall_mem_map,
          List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, valid,
          and_true, true_and]
      exact ⟨_, rfl⟩
    · cases h2 : a.state.tail.headD true <;>
        simp only [ModLeveledGuessInput.guessCalls, h1, h2, Bool.false_eq_true, ↓reduceIte,
          List.forall_mem_singleton, List.not_mem_nil, IsEmpty.forall_iff,
          ModLeveledGuessInput.directArg, valid, implies_true]
      exact ⟨a.challenge, rfl⟩
  have all : ∀ c ∈ replayCalls evalK evalE evalCh world x, valid c := by
    simp only [replayCalls, withReplayArgs, List.forall_mem_cons, List.forall_mem_append]
    exact ⟨True.intro, choice _, True.intro, guess _⟩
  exact all _ h

private theorem listMax_congr_mem {α : Type*} {l : List α} {f g : α → ℕ}
    (h : ∀ a ∈ l, f a = g a) : listMax f l = listMax g l :=
  congrArg (List.foldr max 0) (List.map_congr_left h)

variable {r s : GameCall → ℕ}

private theorem choiceCost_congr (P Q R : ℕ → ℕ) (time : Bool) (x : ChoiceInput)
    (h : ∀ a ∈ choiceCalls evalK evalE x, r a = s a) :
    choiceCost P Q R time evalK evalE (r ∘ .key) (r ∘ .encrypt) (r ∘ .choose) x =
      choiceCost P Q R time evalK evalE (s ∘ .key) (s ∘ .encrypt) (s ∘ .choose) x := by
  set tag := selectorTag (selectorInput x) with htag
  by_cases h₁ : tag.1 = true
  · by_cases h₂ : tag.2 = true
    · simp only [choiceCost, choiceBranchCost, ← htag, h₁, h₂, ite_true]
    · simp only [choiceCalls, ← htag, h₁, h₂, ite_true, Bool.false_eq_true, ite_false,
        List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton] at h
      simp only [choiceCost, choiceBranchCost, ← htag, h₁, h₂, ite_true, Bool.false_eq_true,
        ite_false, ModLeveledChoiceJob.zeroKeyMax, ModLeveledChoiceJob.zeroLinkMax,
        listMax_congr_mem h.1.1, listMax_congr_mem (f := r ∘ .encrypt) (g := s ∘ .encrypt) h.1.2,
        Function.comp_apply, h.2]
  · simp only [choiceCalls, ← htag, h₁, Bool.false_eq_true, ite_false, List.forall_mem_map] at h
    simp only [choiceCost, choiceBranchCost, ← htag, h₁, Bool.false_eq_true, ite_false,
      listMax_congr_mem h, Function.comp_apply]

open ModLeveledGuessInput in
private theorem guessCost_congr (P D : ℕ → ℕ) (time : Bool) (x : ModLeveledGuessInput)
    (h : ∀ a ∈ ModLeveledGuessInput.guessCalls evalE evalCh x, r a = s a) :
    ModLeveledGuessInput.componentCost P D time evalCh evalE
      (r ∘ .choose) (r ∘ .encrypt) (r ∘ .guess) x =
    ModLeveledGuessInput.componentCost P D time evalCh evalE
      (s ∘ .choose) (s ∘ .encrypt) (s ∘ .guess) x := by
  by_cases h₁ : x.state.headD true = true
  · by_cases h₂ : x.state.tail.headD true = true
    · simp only [componentCost, cost, h₁, h₂, ite_true]
    · simp only [guessCalls, h₁, h₂, ite_true, Bool.false_eq_true, ite_false,
        List.forall_mem_singleton] at h
      simp only [componentCost, cost, h₁, h₂, ite_true, Bool.false_eq_true, ite_false,
        Function.comp_apply, h]
  · by_cases enabled : (spliceLayout (core x)).1 = true
    · simp only [guessCalls, h₁, enabled, Bool.false_eq_true, ite_false, ite_true,
        List.forall_mem_append, List.forall_mem_map, withTestArgs, List.forall_mem_cons] at h
      simp only [componentCost, cost, h₁, enabled, Bool.false_eq_true, ite_false, ite_true,
        artifactCost, ModLinkGuessJob.encryptionMax,
        listMax_congr_mem (f := r ∘ .encrypt) (g := s ∘ .encrypt) h.1, testCost, withTestArgs,
        Function.comp_apply, h.2.1, h.2.2.1, h.2.2.2]
    · simp only [componentCost, cost, h₁, enabled, Bool.false_eq_true, ite_false]

private theorem ModLeveledGameParameters.replayCost_congr_of_mem (P Q R U W : ℕ → ℕ)
    (time world : Bool) (x : ModLeveledGameParameters × List Bool)
    (h : ∀ a ∈ replayCalls evalK evalE evalCh world x, r a = s a) :
    let bound := fun H : GameCall → ℕ =>
      replayCost evalK evalE evalCh (H ∘ .key) (H ∘ .encrypt)
        (choiceCost P Q R time evalK evalE (H ∘ .key) (H ∘ .encrypt) (H ∘ .choose))
        (ModLeveledGuessInput.componentCost U W time evalCh evalE
          (H ∘ .choose) (H ∘ .encrypt) (H ∘ .guess)) world x
    bound r = bound s := by
  simp only [replayCalls, withReplayArgs, List.forall_mem_cons, List.forall_mem_append] at h
  obtain ⟨hk, hc, he, hg⟩ := h
  have hc' := choiceCost_congr evalK evalE P Q R time _ hc
  have hg' := guessCost_congr evalE evalCh U W time _ hg
  simp only [replayCost, withReplayArgs, Function.comp_apply, hk, hc', he, hg']

end Calls

/-! ## Participating fair-coin laws and adaptive coupling -/

section ParticipatingLaws

variable (E : Scheme) (adv : Encryption.Adversary)
  (evalK : ℕ → List Bool → List Bool × List Bool)
  (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
  (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
  (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)

/-- The original callback at the operand of an actual call has exactly the distribution of its
deterministic evaluator on a fresh fair block. The recorded seed identifies the occurrence. -/
@[expose] def GameCall.samplerLaw (qK qE qCh qGu : ℕ → ℕ) : GameCall → Prop
  | .key (n, _) => ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n)
  | .encrypt ((n, pk, b), _) =>
    ProbComp.eval (E.encrypt n pk b) = (BitString.uniformList (qE n)).map (evalE (n, pk, b))
  | .choose ((n, pk), _) =>
    ProbComp.eval (adv.choose n pk) = (BitString.uniformList (qCh n)).map (evalCh (n, pk))
  | .guess ((n, state, ct), _) =>
    ProbComp.eval (adv.guess n state ct) =
      (BitString.uniformList (qGu n)).map (evalGu (n, state, ct))

private theorem selected_test_law (bit : Bool) (n : ℕ) (qK qE qCh qGu : ℕ → ℕ)
    (artifact : List (List Bool) × List (List (List Bool)))
    (law : ∀ tape : List Bool, tape.length = qCh n + (qE n + qGu n) →
      ModLeveledGuessInput.withTestArgs evalCh evalE bit ⟨(n, artifact), qCh n, qE n, tape⟩
        fun c e g => ∀ call ∈ [GameCall.choose c, .encrypt e, .guess g],
          call.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) :
    ProbComp.eval (publicKeyGame E adv bit n artifact) =
      (BitString.uniformList (qCh n + (qE n + qGu n))).map
        (publicKeyGameCoins evalCh evalE evalGu bit (qCh n) (qE n) (n, artifact)) := by
  let pk := artifact.1.getD 0 []
  let choose := evalCh (n, encPublicKey artifact)
  let msg := fun s => if bit then (choose s).msg₁ else (choose s).msg₀
  let enc := fun s => evalE (n, pk, msg s)
  let result := fun s t => evalGu (n, (choose s).state, false :: enc s t)
  have calls (s t u : List Bool) (hs : s.length = qCh n) (ht : t.length = qE n)
      (hu : u.length = qGu n) :
      ProbComp.eval (adv.choose n (encPublicKey artifact)) =
        (BitString.uniformList (qCh n)).map choose ∧
      ProbComp.eval (E.encrypt n pk (msg s)) = (BitString.uniformList (qE n)).map (enc s) ∧
      ProbComp.eval (adv.guess n (choose s).state (false :: enc s t)) =
        (BitString.uniformList (qGu n)).map (result s t) := by
    simpa [ModLeveledGuessInput.withTestArgs, List.take_left' hs, List.drop_left' hs,
      List.take_left' ht, List.drop_left' ht, GameCall.samplerLaw, pk, choose, msg, enc, result]
      using law (s ++ (t ++ u)) (by simp [hs, ht, hu])
  let pad (w : ℕ) := List.replicate w false
  trans (BitString.uniformList (qCh n)).bind fun s =>
    (BitString.uniformList (qE n)).bind fun t => (BitString.uniformList (qGu n)).map (result s t)
  · simp only [publicKeyGame, ProbComp.eval_bind,
      (calls (pad _) (pad _) (pad _) List.length_replicate List.length_replicate
        List.length_replicate).1, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    have hs' := BitString.length_of_mem_support_uniformList hs
    rw [show ProbComp.eval (E.encrypt n _ _) = _ from
      (calls s (pad _) (pad _) hs' List.length_replicate List.length_replicate).2.1, PMF.bind_map]
    exact PMF.bind_congr_on_support _ _ _ fun t ht =>
      (calls s t (pad _) hs' (BitString.length_of_mem_support_uniformList ht)
        List.length_replicate).2.2
  · exact (BitString.uniformList_map_split3 _ _ _ _).symm

private theorem zero_law_of_calls (p : ModLeveledGameParameters) (D : ℕ → ℕ)
    (pk : List Bool) (hdepth : p.primitive.depth = D p.primitive.n)
    (hkey : ProbComp.eval (E.keyGen p.primitive.n) =
      (BitString.uniformList p.primitive.keyCoins).map (evalK p.primitive.n))
    (hcap : ∀ s : List Bool, s.length = p.primitive.keyCoins →
      (evalK p.primitive.n s).2.length ≤ p.primitive.capacity)
    (law : ∀ t : List Bool, t.length = p.primitive.zeroLinkPrefix + p.chooseCoins →
      let j := p.zeroChoiceJob pk t
      (∀ a ∈ j.zeroEncryptionCalls (j.zeroKeys evalK),
        let ((n, key, b), _) := a
        ProbComp.eval (E.encrypt n key b) =
          (BitString.uniformList p.primitive.encCoins).map (evalE (n, key, b))) ∧
      (let ((n, artifact), _) := p.zeroChoiceArg evalK evalE pk t
       ProbComp.eval (adv.choose n artifact) =
         (BitString.uniformList p.chooseCoins).map (evalCh (n, artifact)))) :
    let m := p.primitive
    ProbComp.eval ((zeroLinkAdversary E D adv).choose m.n pk) =
      (BitString.uniformList (m.depth * m.keyCoins +
        (m.depth * m.capacity * m.encCoins + p.chooseCoins))).map
        (zeroLinkChooseCoins evalK evalE evalCh m.n m.depth m.capacity m.keyCoins
          m.encCoins pk) := by
  dsimp only
  let m := p.primitive
  let K := m.depth * m.keyCoins
  let L := m.depth * m.capacity * m.encCoins
  let keys := fun s => (BitString.listRows m.depth m.keyCoins s).map (evalK m.n)
  let all := fun s => (pk, ((keys s).headD ([], [])).2) :: keys s
  let links := fun s => Scheme.encryptKeyLinksCoins evalE m.n m.encCoins m.capacity true (all s)
  let art := fun s t => encPublicKey (pk :: (keys s).map Prod.fst, links s t)
  have laws (s t u : List Bool) (hs : s.length = K) (ht : t.length = L)
      (hu : u.length = p.chooseCoins) :
      (∀ a ∈ keyLinkEncryptionCalls m.n m.encCoins m.capacity true (all s) t,
        let ((k, key, b), _) := a
        ProbComp.eval (E.encrypt k key b) = (BitString.uniformList m.encCoins).map
          (evalE (k, key, b))) ∧
      ProbComp.eval (adv.choose m.n (art s t)) =
        (BitString.uniformList p.chooseCoins).map (evalCh (m.n, art s t)) := by
    have hst : (s ++ t).length = m.zeroLinkPrefix := by
      simp [hs, ht, K, L, ModLeveledPrimitiveParameters.zeroLinkPrefix]
    have h := law ((s ++ t) ++ u) (by rw [List.length_append, hst, hu])
    change s.length = p.primitive.depth * p.primitive.keyCoins at hs
    change t.length = p.primitive.depth * p.primitive.capacity * p.primitive.encCoins at ht
    simpa only [ModLeveledGameParameters.zeroChoiceJob, ModLeveledGameParameters.zeroChoiceArg,
      ModLeveledChoiceJob.zeroEncryptionCalls, ModLeveledChoiceJob.zeroKeys,
      ModLeveledChoiceJob.zeroKeySeeds, ModLeveledChoiceJob.zeroArtifact,
      List.take_left' hst, List.take_left' hs, List.drop_left' hs,
      List.take_of_length_le ht.le, all, keys, art, links, m] using h
  trans (BitString.uniformList K).bind fun s => (BitString.uniformList L).bind fun t =>
    (BitString.uniformList p.chooseCoins).map (evalCh (m.n, art s t))
  · simp only [zeroLinkAdversary, ProbComp.eval_bind, ← hdepth,
      ProbComp.eval_replicate_of_uniformList _ _ _ _ hkey, PMF.bind_map, Function.comp_def]
    apply PMF.bind_congr_on_support
    intro s hs
    have hs' := BitString.length_of_mem_support_uniformList hs
    have cap : ∀ k ∈ keys s, k.2.length ≤ m.capacity := by
      intro k hk
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hk
      exact hcap _ (BitString.length_of_mem_listRows hr)
    have head : ((keys s).headD ([], [])).2.length ≤ m.capacity := by
      generalize ht : keys s = ks at cap ⊢
      cases ks with | nil => simp | cons k ks => exact cap k (by simp)
    have hlaws := laws s (List.replicate L false) (List.replicate p.chooseCoins false) hs'
      List.length_replicate List.length_replicate
    have hlinks := E.eval_encryptKeyLinks_eq_map_coins_of_calls evalE m.n m.encCoins m.capacity
      true (all s) _
      (List.forall_mem_cons.mpr ⟨head, cap⟩) hlaws.1
    have hlen : ((all s).zip (all s).tail).length = m.depth := by simp [all, keys]
    simp only [ite_true, hlen, ← Nat.mul_assoc] at hlinks
    change ((ProbComp.eval (E.encryptZeroKeyLinks m.n (all s))).bind _) = _
    rw [hlinks, PMF.bind_map]
    apply PMF.bind_congr_on_support
    intro t ht
    exact (laws s t (List.replicate p.chooseCoins false) hs'
      (BitString.length_of_mem_support_uniformList ht) List.length_replicate).2
  · exact (BitString.uniformList_map_split3 _ _ _ _).symm

private abbrev metadata (i D C qK qE qCh qGu : ℕ → ℕ) (n : ℕ) :=
  (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).1

private theorem choice_law_of_calls (i D C qK qE qCh qGu : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (hkey : ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n))
    (hcap : ∀ s : List Bool, s.length = qK n → (evalK n s).2.length ≤ C n)
    (law : ∀ t : List Bool,
        t.length = (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).1.choiceBudget →
      ∀ a ∈ ModLeveledGameParameters.choiceCalls evalK evalE
        ⟨(ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).1, pk, t⟩,
        a.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) :
    let p := (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).1
    ProbComp.eval ((modLeveledAdversary E i D C adv).choose n pk) =
      (BitString.uniformList p.choiceBudget).map (p.choose evalK evalE evalCh pk) := by
  let p := metadata i D C qK qE qCh qGu n
  let pad := List.replicate (i n) false
  have hpad : pad.length = i n := List.length_replicate
  have hzPad : BitString.binaryValue pad = 0 := BitString.binaryValue_replicate_false _
  apply eval_modLeveledAdversary_choose_eq_map_coins E adv i D C evalK
    (fun a seed => zeroLinkChooseCoins evalK evalE evalCh a.1 (D a.1) (C a.1) (qK a.1) (qE a.1)
      a.2 seed) n (qK n) (D n * qK n + (D n * C n * qE n + qCh n)) pk hkey
  · intro enabled
    obtain ⟨first, hf, htag⟩ : ∃ first : List Bool, first.length = i n ∧
        ModLeveledGameParameters.selectorTag ⟨p.primitive, first, pad, pad⟩ = (true, false) := by
      rcases enabled with h | ⟨first, hf, h₀, h₁⟩
      · exact ⟨pad, hpad, by simp [ModLeveledGameParameters.selectorTag, p, metadata,
          ModLeveledGameParameters.sampleInput, ModLeveledGameParameters.prepare, h]⟩
      · exact ⟨first, hf, by simp [ModLeveledGameParameters.selectorTag, p, metadata,
          ModLeveledGameParameters.sampleInput, ModLeveledGameParameters.prepare, h₀, h₁, hzPad]⟩
    apply zero_law_of_calls E adv evalK evalE evalCh p D pk rfl hkey hcap
    intro t ht
    have hw : (first ++ (pad ++ (pad ++ t))).length = p.choiceBudget := by
      change t.length = D n * qK n + D n * C n * qE n + qCh n at ht
      change _ = 3 * i n + (D n * qK n + (D n * C n * qE n + qCh n))
      simp only [List.length_append, hf, hpad, ht]
      omega
    have h := law (first ++ (pad ++ (pad ++ t))) hw
    change ∀ a ∈ ModLeveledGameParameters.choiceCalls evalK evalE
      ⟨p, pk, first ++ (pad ++ (pad ++ t))⟩, _ at h
    have tag : ModLeveledGameParameters.selectorTag
        (ModLeveledGameParameters.selectorInput ⟨p, pk, first ++ (pad ++ (pad ++ t))⟩) =
        (true, false) := by
      change ModLeveledGameParameters.selectorTag
        ⟨p.primitive, (first ++ (pad ++ (pad ++ t))).take (i n),
          (((first ++ (pad ++ (pad ++ t))).drop (i n)).take (i n)),
          ((((first ++ (pad ++ (pad ++ t))).drop (i n)).drop (i n)).take (i n))⟩ = _
      simpa only [List.take_left' hf, List.drop_left' hf, List.take_left' hpad,
        List.drop_left' hpad] using htag
    have cut : ModLeveledGameParameters.zeroInput ⟨p, pk, first ++ (pad ++ (pad ++ t))⟩ =
        ⟨p, pk, t⟩ := by
      change (⟨p, pk, (((first ++ (pad ++ (pad ++ t))).drop (i n)).drop (i n)).drop (i n)⟩ :
        ModLeveledGameParameters.ChoiceInput) = _
      simp only [List.drop_left' hf, List.drop_left' hpad]
    simp only [ModLeveledGameParameters.choiceCalls, tag, cut, ite_true, Bool.false_eq_true,
      ite_false, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton] at h
    exact ⟨fun a ha => by
      obtain ⟨⟨k, key, b⟩, seed⟩ := a
      have he := h.1.2 ((k, key, b), seed) ha
      obtain ⟨_, _, _, _, _, _, eq⟩ := keyLinkEncryptionCalls_input ha
      obtain rfl : k = n := congrArg (fun x => x.1.1) eq
      exact he, h.2⟩
  · omega

private theorem active_guess_law (i D C qK qE qCh qGu : ℕ → ℕ) (n : ℕ) (bit : Bool)
    (before : List (List Bool × List Bool)) (pred : List Bool × List Bool) (pk : List Bool)
    (after : List (List Bool × List Bool)) (cut : ℕ) (ct : List Bool)
    (hlen : before.length + after.length + 1 = D n) (hcut : cut < pred.2.length)
    (hcap : ∀ k ∈ before ++ pred :: after, k.2.length ≤ C n)
    (law : ∀ t : List Bool, t.length = leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n) →
      ∀ a ∈ ModLeveledGuessInput.guessCalls evalE evalCh ⟨metadata i D C qK qE qCh qGu n,
        false :: bit :: Scheme.activeLinkState before pred pk after cut, ct, t⟩,
        a.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) :
    ProbComp.eval (E.guessLink (publicKeyGame E adv bit) n
        (Scheme.activeLinkState before pred pk after cut) ct) =
      (BitString.uniformList (leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n))).map
        (Scheme.guessLinkCoins evalE (publicKeyGameCoins evalCh evalE evalGu bit (qCh n) (qE n))
          n (qE n) (C n) (Scheme.activeLinkState before pred pk after cut) ct) := by
  let target := (pk, List.replicate pred.2.length false)
  let front := ((before.length + after.length + 1) * C n - 1) * qE n
  let tail := qCh n + (qE n + qGu n)
  let keys := before ++ pred :: target :: after
  let links := Scheme.spliceEncryptedKeyLinkCoins evalE n (qE n) (C n) before pred target after
    cut ct
  let art := fun s => (keys.map Prod.fst, links s)
  have hpred := hcap pred (by simp)
  have size : front + tail = leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n) := by
    have hsp := leveledGuessCoinBudget_split (qE := qE n) (qCh := qCh n) (qGu := qGu n)
      (by omega : 0 < D n) (by omega : 0 < C n)
    dsimp only [front, tail]
    rw [hlen]
    omega
  have calls (s t : List Bool) (hs : s.length = front) (ht : t.length = tail) :
      (∀ a ∈ spliceEncryptionCalls n (qE n) (C n) before pred target after cut s,
        (GameCall.encrypt a).samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) ∧
      ModLeveledGuessInput.withTestArgs evalCh evalE bit ⟨(n, art s), qCh n, qE n, t⟩
        (fun c e g => ∀ a ∈ [GameCall.choose c, .encrypt e, .guess g],
          a.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) := by
    have all := law (s ++ t) (by rw [List.length_append, hs, ht, size])
    dsimp only [front] at hs
    simpa only [ModLeveledGuessInput.guessCalls, List.headD_cons, List.tail_cons,
      Bool.false_eq_true, ite_false, ModLeveledGuessInput.core, ModLeveledGuessInput.spliceLayout,
      Scheme.linkStateDecoder_decode_active, ite_true, ModLeveledGuessInput.job,
      ModLinkGuessJob.encryptionCalls, ModLinkGuessJob.replacement, ModLeveledGuessInput.testArg,
      ModLinkGuessJob.artifact, ModLinkGuessJob.keys, ModLeveledGuessInput.withTestArgs,
      List.forall_mem_append, List.forall_mem_map, List.take_left' hs, List.drop_left' hs,
      metadata, ModLeveledGameParameters.sampleInput, ModLeveledGameParameters.prepare,
      target, keys, art, links] using all
  have hwidth : ∀ k ∈ keys, k.2.length ≤ C n := by
    intro k hk
    simp only [keys, List.mem_append, List.mem_cons] at hk
    rcases hk with hk | rfl | rfl | hk
    · exact hcap _ (by simp [hk])
    · exact hpred
    · simpa [target] using hpred
    · exact hcap _ (by simp [hk])
  have he := (calls (List.replicate front false) (List.replicate tail false)
    List.length_replicate List.length_replicate).1
  have hsplice := E.eval_spliceEncryptedKeyLink_eq_map_coins_of_calls evalE n (qE n) (C n)
    before pred target after cut ct _
    hcut hwidth (fun a ha => by
      obtain ⟨_, _, _, _, _, rfl⟩ := spliceEncryptionCalls_input ha
      exact he _ ha)
  rw [Scheme.guessLink_active, ProbComp.eval_bind, hsplice, PMF.bind_map, ← size]
  trans (BitString.uniformList front).bind fun s => (BitString.uniformList tail).map
    (publicKeyGameCoins evalCh evalE evalGu bit (qCh n) (qE n) (n, art s))
  · apply PMF.bind_congr_on_support
    intro s hs
    apply selected_test_law E adv evalK evalE evalCh evalGu bit n qK qE qCh qGu
    exact fun t ht => (calls s t (BitString.length_of_mem_support_uniformList hs) ht).2
  · unfold Scheme.guessLinkCoins
    simp only [Scheme.linkStateDecoder_decode_active, ite_true]
    exact (BitString.uniformList_map_split _ _ _).symm

private theorem guess_law_of_calls (i D C qK qE qCh qGu : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (choice : Encryption.ChoiceOut Bool) (ct : List Bool)
    (hwidth : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, k.2.length ≤ C n)
    (hchoice : choice ∈ (ProbComp.eval ((modLeveledAdversary E i D C adv).choose n pk)).support)
    (law : ∀ t : List Bool, t.length = leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n) →
      ∀ a ∈ ModLeveledGuessInput.guessCalls evalE evalCh
        ⟨(ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).1, choice.state, ct, t⟩,
        a.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) :
    let p := (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).1
    ProbComp.eval ((modLeveledAdversary E i D C adv).guess n choice.state ct) =
      (BitString.uniformList (leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n))).map
        (p.guess evalCh evalE evalGu choice.state ct) := by
  let p := metadata i D C qK qE qCh qGu n
  let budget := leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n)
  have link (bit : Bool) (c : Encryption.ChoiceOut Bool)
      (hc : c ∈ (ProbComp.eval
        ((E.modLinkAdversary i D C (publicKeyGame E adv bit)).choose n pk)).support)
      (hl : ∀ t : List Bool, t.length = budget →
        ∀ a ∈ ModLeveledGuessInput.guessCalls evalE evalCh ⟨p, false :: bit :: c.state, ct, t⟩,
          a.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) :
      ProbComp.eval (E.guessLink (publicKeyGame E adv bit) n c.state ct) =
        (BitString.uniformList budget).map (Scheme.guessLinkCoins evalE
          (publicKeyGameCoins evalCh evalE evalGu bit (qCh n) (qE n)) n (qE n) (C n)
          c.state ct) := by
    rcases E.modLinkAdversary_choose_support i D C _ n pk c hc with rfl |
      ⟨before, pred, after, cut, hlen, hkeys, _, hcut, rfl⟩
    · simp only [Scheme.rejectLinkChoice, Scheme.guessLink_reject, ProbComp.eval_pure,
        Scheme.guessLinkCoins, Scheme.linkStateDecoder_decode_reject, Bool.false_eq_true,
        ↓reduceIte, PMF.map, Function.comp_def, PMF.bind_const]
    · exact active_guess_law E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu n bit
        before pred pk after cut ct hlen hcut (fun k hk => hwidth _ (hkeys k hk)) hl
  change ProbComp.eval _ = (BitString.uniformList budget).map
    (modLeveledGuessCoins evalCh evalE evalGu n (C n) (qE n) (qCh n) (qGu n) choice.state ct)
  unfold modLeveledGuessCoins
  rcases modLeveledAdversary_choose_support E adv i D C n pk choice hchoice with rfl |
    ⟨chosen, hchosen, rfl⟩ | ⟨chosen, hchosen, rfl⟩ | ⟨chosen, _, rfl⟩
  · simp only [modLeveledAdversary, leveledAdversary, rejectLeveledChoice, List.headD_cons,
      List.tail_cons, ↓reduceIte, ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_const]
  · simpa only [modLeveledAdversary, leveledAdversary, tagLeveledChoice, List.headD_cons,
      List.tail_cons, Bool.false_eq_true, ite_false, Scheme.linkAdversary]
      using link false chosen hchosen law
  · simpa only [modLeveledAdversary, leveledAdversary, tagLeveledChoice, swapLeveledChoice,
      List.headD_cons, List.tail_cons, Bool.false_eq_true, ite_false, ite_true,
      Scheme.linkAdversary] using link true chosen hchosen law
  · have h := law (List.replicate budget false) List.length_replicate
    have hlaw : ProbComp.eval (adv.guess n chosen.state (false :: ct)) =
        (BitString.uniformList (qGu n)).map (evalGu (n, chosen.state, false :: ct)) :=
      h (.guess (ModLeveledGuessInput.directArg
        ⟨p, true :: false :: chosen.state, ct, List.replicate budget false⟩))
        (by simp [ModLeveledGuessInput.guessCalls, tagLeveledChoice, p, metadata])
    have hfits : qGu n ≤ budget := by
      dsimp only [budget, leveledGuessCoinBudget]
      omega
    rw [← BitString.uniformList_take hfits, PMF.map_comp] at hlaw
    simpa only [modLeveledAdversary, leveledAdversary, zeroLinkAdversary, tagLeveledChoice,
      List.headD_cons, List.tail_cons, Bool.false_eq_true, ite_false,
      ite_true, Function.comp_def] using hlaw

/-- Couple the original game to the complete tape by using its callback sampler law only
at operands appearing on some complete tape in the specified challenge world. -/
theorem eval_game_eq_map_of_participating (i D C qK qE qCh qGu : ℕ → ℕ)
    (world : Bool) (n : ℕ)
    (hcap : ∀ s : List Bool, s.length = qK n → (evalK n s).2.length ≤ C n)
    (law : ∀ tape : List Bool, tape.length = (sampleInput i D C qK qE qCh qGu n).2 →
      ∀ c ∈ replayCalls evalK evalE evalCh world ((sampleInput i D C qK qE qCh qGu n).1, tape),
      c.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt (modLeveledAdversary E i D C adv) world n) =
      (BitString.uniformList (sampleInput i D C qK qE qCh qGu n).2).map
        (modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world n) := by
  let p := (sampleInput i D C qK qE qCh qGu n).1
  let G := leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n)
  let msg := fun (out : Encryption.ChoiceOut Bool) =>
    if world then out.msg₁ else out.msg₀
  let chosen := fun ks => p.choose evalK evalE evalCh (evalK n ks).1
  let challenge := fun ks cs => evalE (n, (evalK n ks).1, msg (chosen ks cs))
  let finish := fun ks cs es =>
    p.guess evalCh evalE evalGu (chosen ks cs).state (challenge ks cs es)
  let fair := GameCall.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu
  have packed (ks cs es gs : List Bool) (hk : ks.length = qK n)
      (hc : cs.length = p.choiceBudget) (he : es.length = qE n) (hg : gs.length = G) :
      fair (.key (n, ks)) ∧
      (∀ c ∈ choiceCalls evalK evalE ⟨p, (evalK n ks).1, cs⟩, fair c) ∧
      fair (.encrypt ((n, (evalK n ks).1, msg (chosen ks cs)), es)) ∧
      ∀ c ∈ ModLeveledGuessInput.guessCalls evalE evalCh
        ⟨p, (chosen ks cs).state, challenge ks cs es, gs⟩, fair c := by
    have ht : (ks ++ (cs ++ (es ++ gs))).length = (sampleInput i D C qK qE qCh qGu n).2 := by
      simp only [List.length_append, hk, hc, he, hg]
      rfl
    have h : ∀ c ∈ replayCalls evalK evalE evalCh world (p, ks ++ (cs ++ (es ++ gs))), fair c :=
      law _ ht
    simp only [replayCalls, withReplayArgs, show p.primitive.keyCoins = qK n from rfl,
      show p.primitive.encCoins = qE n from rfl, ← hk, ← hc, ← he, List.take_left,
      List.drop_left, List.forall_mem_cons, List.forall_mem_append] at h
    exact h
  let pad (w : ℕ) := List.replicate w false
  have hkey : ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n) :=
    (packed (pad _) (pad _) (pad _) (pad _) List.length_replicate List.length_replicate
      List.length_replicate List.length_replicate).1
  have hw (k) (hk : k ∈ (ProbComp.eval (E.keyGen n)).support) : k.2.length ≤ C n := by
    obtain ⟨seed, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hkey ▸ hk)
    exact hcap _ (BitString.length_of_mem_support_uniformList hs)
  simp only [Encryption.game, Encryption.gameOn, ↓reduceIte, ProbComp.eval_bind, hkey, PMF.bind_map]
  trans (BitString.uniformList (qK n)).bind fun ks =>
    (BitString.uniformList p.choiceBudget).bind fun cs =>
      (BitString.uniformList (qE n)).bind fun es => (BitString.uniformList G).map (finish ks cs es)
  · refine PMF.bind_congr_on_support _ _ _ fun ks hks => ?_
    have hk := BitString.length_of_mem_support_uniformList hks
    have hch := choice_law_of_calls E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu n
      (evalK n ks).1 hkey hcap fun cs hc =>
        (packed ks cs (pad _) (pad _) hk hc List.length_replicate List.length_replicate).2.1
    simp only [Function.comp_def, hch, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun cs hcs => ?_
    have hc := BitString.length_of_mem_support_uniformList hcs
    have henc : ProbComp.eval (E.encrypt n (evalK n ks).1 (msg (chosen ks cs))) =
        (BitString.uniformList (qE n)).map (challenge ks cs) :=
      (packed ks cs (pad _) (pad _) hk hc List.length_replicate List.length_replicate).2.2.1
    rw [henc, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun es hes =>
      guess_law_of_calls E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu n
        (evalK n ks).1 (chosen ks cs) (challenge ks cs es) hw
        (hch ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨cs, hcs, rfl⟩)
        fun gs hg =>
          (packed ks cs es gs hk hc (BitString.length_of_mem_support_uniformList hes) hg).2.2.2
  simp_rw [← BitString.uniformList_map_split3 p.choiceBudget (qE n) G]
  exact (BitString.uniformList_map_split _ _ _).symm

end ParticipatingLaws

/-! ## Output-length bounds and transcript reply congruence -/

/-- The public key, secret key, ciphertext and saved state length bounds for the output of an
actual native component call. A Boolean guess requires no variable-length envelope. -/
@[expose] def GameCall.outputBound (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (K C L V : ℕ) : GameCall → Prop
  | .key (n, s) =>
    let (pk, sk) := evalK n s
    pk.length ≤ K ∧ sk.length ≤ C
  | .encrypt (a, s) => (evalE a s).length ≤ L
  | .choose (a, s) => (evalCh a s).state.length ≤ V
  | .guess _ => True

private def GameCall.sameReply
    (evalE altE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh altCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool) : GameCall → Prop
  | .key _ | .guess _ => True
  | .encrypt (a, s) => evalE a s = altE a s
  | .choose (a, s) => evalCh a s = altCh a s

section OutputCongr

variable {evalE altE : (ℕ × List Bool × Bool) → List Bool → List Bool}
  {evalCh altCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
  (evalK : ℕ → List Bool → List Bool × List Bool)

private theorem sizeMax_congr {α : Type*} {xs : List α} {f g : α → List Bool}
    (h : ∀ x ∈ xs, f x = g x) :
    listMax (fun x => (f x).length) xs = listMax (fun x => (g x).length) xs :=
  congrArg (List.foldr max 0) (List.map_congr_left fun x hx => congrArg List.length (h x hx))

private theorem zero_congr (p : ModLeveledGameParameters) (pk tape)
    (h : let j := p.zeroChoiceJob pk tape
      ∀ a ∈ j.zeroEncryptionCalls (j.zeroKeys evalK), evalE a.1 a.2 = altE a.1 a.2) :
    let j := p.zeroChoiceJob pk tape
    j.zeroSize evalK evalE = j.zeroSize evalK altE ∧
      p.zeroChoiceArg evalK evalE pk tape = p.zeroChoiceArg evalK altE pk tape := by
  let j := p.zeroChoiceJob pk tape
  have hlen := sizeMax_congr h
  have hout := Scheme.encryptKeyLinksCoins_congr_of_calls h
  constructor
  · simp only [ModLeveledChoiceJob.zeroSize, ModLeveledChoiceJob.zeroLinkMax, hlen]
  · simp only [zeroChoiceArg, ModLeveledChoiceJob.zeroArtifact, hout]

private theorem choice_congr (P Q R : ℕ → ℕ) (time : Bool) (charge : GameCall → ℕ)
    (x : ChoiceInput)
    (h : ∀ c ∈ choiceCalls evalK evalE x, GameCall.sameReply evalE altE evalCh altCh c) :
    x.parameters.choose evalK evalE evalCh x.targetKey x.tape =
        x.parameters.choose evalK altE altCh x.targetKey x.tape ∧
      choiceCost P Q R time evalK evalE (charge ∘ .key) (charge ∘ .encrypt) (charge ∘ .choose) x =
        choiceCost P Q R time evalK altE (charge ∘ .key) (charge ∘ .encrypt)
          (charge ∘ .choose) x := by
  set tag := selectorTag (selectorInput x) with htag
  rw [choose_eq_dispatch evalK evalE evalCh x, choose_eq_dispatch evalK altE altCh x]
  by_cases live : tag.1 = true
  · by_cases reject : tag.2 = true
    · simp only [choiceCost, choiceBranchCost, ← htag, live, reject, ite_true, and_self]
    · simp only [choiceCalls, ← htag, live, reject, Bool.false_eq_true, ite_true, ite_false,
        List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton] at h
      have hf := zero_congr evalK (zeroInput x).parameters (zeroInput x).targetKey
        (zeroInput x).tape h.1.2
      have hz := (zeroLinkChooseCoins_eq _ evalK evalE evalCh _ _).trans
        ((h.2 : evalCh _ _ = altCh _ _).trans
          ((congrArg (fun p => altCh p.1 p.2) hf.2).trans
            (zeroLinkChooseCoins_eq _ evalK altE altCh _ _).symm))
      simp only [choiceCost, choiceBranchCost, ← htag, live, reject, Bool.false_eq_true,
        ite_true, ite_false, hf.1, hf.2, and_true]
      exact congrArg (tagLeveledChoice true false) hz
  · simp only [choiceCost, choiceBranchCost, ← htag, live, Bool.false_eq_true,
      ite_false, and_self, eq_self]

open ModLeveledGuessInput in
private theorem test_congr (bit : Bool) (p : ModLeveledGuessTestInput) (charge : GameCall → ℕ)
    (h : ∀ c ∈ withTestArgs evalCh evalE bit p (fun a e g =>
      [GameCall.choose a, .encrypt e, .guess g]), GameCall.sameReply evalE altE evalCh altCh c) :
    testCost evalCh evalE (charge ∘ .choose) (charge ∘ .encrypt) (charge ∘ .guess) bit p =
      testCost altCh altE (charge ∘ .choose) (charge ∘ .encrypt) (charge ∘ .guess) bit p := by
  simp only [withTestArgs, List.forall_mem_cons, GameCall.sameReply] at h
  simp only [testCost, withTestArgs, ← h.1, ← h.2.1]

open ModLeveledGuessInput in
private theorem guess_congr (P D : ℕ → ℕ) (time : Bool) (charge : GameCall → ℕ)
    (x : ModLeveledGuessInput)
    (h : ∀ c ∈ guessCalls evalE evalCh x, GameCall.sameReply evalE altE evalCh altCh c) :
    componentCost P D time evalCh evalE (charge ∘ .choose) (charge ∘ .encrypt) (charge ∘ .guess) x =
      componentCost P D time altCh altE (charge ∘ .choose) (charge ∘ .encrypt)
        (charge ∘ .guess) x := by
  by_cases direct : x.state.headD true = true
  · simp only [componentCost, cost, direct, ite_true]
  · by_cases active : (spliceLayout (core x)).1 = true
    · simp only [guessCalls, direct, active, Bool.false_eq_true, ite_false, ite_true,
        List.forall_mem_append, List.forall_mem_map] at h
      have he : ∀ a ∈ (job x).encryptionCalls, evalE a.1 a.2 = altE a.1 a.2 := h.1
      have hs := sizeMax_congr he
      have ha := Scheme.spliceEncryptedKeyLinkCoins_congr_of_calls
        (challenge := (job x).challenge) he
      have args : testArg evalE x = testArg altE x := by
        simp only [testArg, ModLinkGuessJob.artifact, ha]
      have ht := test_congr (x.state.tail.headD true) (testArg evalE x) charge h.2
      simp only [componentCost, cost, direct, active, Bool.false_eq_true, ite_false, ite_true,
        artifactCost, ModLinkGuessJob.encryptionMax, hs, ← args, ht]
    · simp only [componentCost, cost, direct, active, Bool.false_eq_true, ite_false]

private theorem ModLeveledGameParameters.replayCost_congr_of_replies
    (P Q R U W : ℕ → ℕ) (time world : Bool) (x : ModLeveledGameParameters × List Bool)
    (charge : GameCall → ℕ)
    (h : ∀ c ∈ replayCalls evalK evalE evalCh world x,
      GameCall.sameReply evalE altE evalCh altCh c) :
    let cost := fun e ch => replayCost evalK e ch (charge ∘ .key) (charge ∘ .encrypt)
      (choiceCost P Q R time evalK e (charge ∘ .key) (charge ∘ .encrypt) (charge ∘ .choose))
      (ModLeveledGuessInput.componentCost U W time ch e (charge ∘ .choose) (charge ∘ .encrypt)
        (charge ∘ .guess)) world x
    cost evalE evalCh = cost altE altCh := by
  simp only [replayCalls, withReplayArgs, List.forall_mem_cons, List.forall_mem_append] at h
  obtain ⟨_, hc, he, hg⟩ := h
  obtain ⟨hchoice, hcost⟩ := choice_congr evalK P Q R time charge _ hc
  have hguess := guess_congr U W time charge _ hg
  dsimp only [GameCall.sameReply] at he
  simp only [replayCost, withReplayArgs, ← hchoice, ← he, hcost, hguess]

private theorem ModLeveledGameParameters.key_bounds_of_outputs
    {i D C qK qE qCh qGu K L V : ℕ → ℕ} {world : Bool}
    (h : ∀ a : ModLeveledAllocatedTape i D C qK qE qCh qGu,
      ∀ c ∈ replayCalls evalK evalE evalCh world (ModLeveledAllocatedTape.toReplay a),
        GameCall.outputBound evalK evalE evalCh (K a.n) (C a.n) (L a.n) (V a.n) c)
    (n : ℕ) (seed : List Bool) (hlen : seed.length = qK n) :
    (evalK n seed).1.length ≤ K n ∧ (evalK n seed).2.length ≤ C n := by
  let tail := modLeveledChooseCoinBudget (i n) (D n) (C n) (qK n) (qE n) (qCh n) +
    (qE n + leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n))
  let tape := seed ++ List.replicate tail false
  let a : ModLeveledAllocatedTape i D C qK qE qCh qGu :=
    ⟨n, tape, by simp [tape, sampleInput, modLeveledGameCoinBudget, tail, hlen]⟩
  have ht : tape.take (qK n) = seed := by simp [tape, ← hlen]
  have hk : GameCall.key (n, tape.take (qK n)) ∈
      replayCalls evalK evalE evalCh world (ModLeveledAllocatedTape.toReplay a) :=
    List.mem_cons_self
  exact h a _ (ht ▸ hk)

end OutputCongr

/-! ## Component-clock replay bounds and uniform finite machines -/

namespace ModLeveledGameParameters

/-- Native cost of one resource at a fixed parameter. The allocations for the external
adversary and its saved-state bound enter outside the primitive preprocessing polynomial. -/
@[expose] def allocatedCost (P : ℕ → ℕ) (time : Bool) (m : ModLeveledPrimitiveParameters)
    (qCh qGu K L V RK RE RC RG : ℕ) : ℕ :=
  P (m.resourceSize K L) +
    modLeveledGameCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins qCh qGu +
    V + componentBound time m.depth m.capacity RK RE RC RG

private theorem cost_parts (time : Bool) (m : ModLeveledPrimitiveParameters) (K E C G : ℕ) :
    let all := componentBound time m.depth m.capacity K E C G
    K ≤ all ∧ E ≤ all ∧
      (if time then (m.depth + 1) * K + (m.depth * m.capacity + 1) * E + C
        else max K (max E C)) ≤ all ∧
      (if time then (m.depth * m.capacity + 1) * E + C + G else max E (max C G)) ≤ all := by
  have hK := Nat.le_mul_of_pos_left K (Nat.succ_pos m.depth)
  have hE := Nat.le_mul_of_pos_left E (Nat.succ_pos (m.depth * m.capacity))
  cases time <;> simp only [componentBound, Bool.false_eq_true, ite_false, ite_true,
    Nat.succ_eq_add_one] at * <;> omega

end ModLeveledGameParameters

private theorem exists_scalarCost_le (P Q R U W : ℕ → ℕ)
    (hP : PolynomiallyBounded P) (hmP : Monotone P) (hQ : PolynomiallyBounded Q) (hmQ : Monotone Q)
    (hR : PolynomiallyBounded R) (hmR : Monotone R) (hU : PolynomiallyBounded U)
    (hW : PolynomiallyBounded W) :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧
    ∀ (E : Scheme) (adv : Encryption.Adversary)
      (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (i D C qK qE qCh qGu K L V : ℕ → ℕ) (world : Bool)
      (a : ModLeveledAllocatedTape i D C qK qE qCh qGu) (time : Bool)
      (rk : ℕ × List Bool → ℕ) (re : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (rc : (ℕ × List Bool) × List Bool → ℕ) (rg : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (k e ch gu : ℕ),
    let m := fun n => (⟨n, i n, D n, C n, qK n, qE n⟩ : ModLeveledPrimitiveParameters)
    let x := (prepare (m a.n) (qCh a.n) (qGu a.n), a.tape)
    ProbComp.eval (E.keyGen a.n) = (BitString.uniformList (qK a.n)).map (evalK a.n) →
    (∀ seed : List Bool, seed.length = qK a.n → rk (a.n, seed) ≤ k) →
    ModLeveledGuessInput.ComponentBounds E adv (m a.n) (K a.n) (L a.n) (qCh a.n) (qGu a.n)
      (V a.n) ch e gu evalCh evalE rc re rg →
    replayCost evalK evalE evalCh rk re (choiceCost P Q R time evalK evalE rk re rc)
      (ModLeveledGuessInput.componentCost U W time evalCh evalE rc re rg) world x ≤
      (66 + 256 + 2304) * (allocatedCost F time (m a.n) (qCh a.n) (qGu a.n)
        (K a.n) (L a.n) (V a.n) k e ch gu + 1) := by
  obtain ⟨FC, hFC, _, HC⟩ :=
    exists_choiceCost_le_of_allocated P Q R hP hmP hQ hmQ hR hmR
  obtain ⟨FG, hFG, HG⟩ := ModLeveledGuessInput.exists_supported_guess_envelope U W hU hW
  obtain ⟨c, d, hgrowth⟩ := polynomiallyBounded_iff_le.mp hFG
  obtain ⟨size, hsize, _, hdom⟩ := ModLeveledGuessInput.exists_primitiveSize_majorant
  let F := fun s => s + FC s + c * (size s + 1) ^ d
  have hF : PolynomiallyBounded F := by
    dsimp only [F]
    fun_prop
  refine ⟨F, hF, ?_⟩
  intro E adv evalK evalE evalCh i D C qK qE qCh qGu K L V world a time rk re rc rg k e ch gu
    m x keyBound hk h
  let n := a.n
  let s := (m n).resourceSize (K n) (L n)
  let B := modLeveledGameCoinBudget (i n) (D n) (C n) (qK n) (qE n) (qCh n) (qGu n)
  let all := componentBound time (D n) (C n) k e ch gu
  have parts := cost_parts time (m n) k e ch gu
  change k ≤ all ∧ e ≤ all ∧ _ ∧ _ at parts
  have encBound (pk : List Bool) (hpk : pk.length ≤ K n) (b : Bool) :=
    h.encrypt pk hpk b
  change _ ≤ (66 + 256 + 2304) * (F s + B + V n + all + 1)
  apply replayCost_le_of_supported E adv evalK evalE evalCh i D C qK qE qCh qGu world
    n (K n) (L n) (F s + B + V n + all) 256 2304 rk re _ _
    keyBound h.keys encBound (fun art ha => (h.choose art ha).1) a.tape a.length_eq
  · change s + a.tape.length ≤ _
    rw [show a.tape.length = B from a.length_eq]
    dsimp only [F]
    omega
  · intro seed hseed
    exact (hk seed hseed).trans (by omega)
  · intro pk hpk b seed hseed
    exact (h.encCost pk hpk b seed hseed).trans (by omega)
  · intro target htarget seed hseed
    have z := HC (m n) (qCh n) (qGu n) (K n) (L n) E evalK evalE time rk re rc k e ch
      target seed htarget keyBound h.keys h.encrypt hk h.encCost h.choiceCost hseed
    apply z.trans
    change 256 * (FC s + B + _) ≤ _
    dsimp only [F, all, s, m, n, ModLeveledPrimitiveParameters.resourceSize] at parts ⊢
    omega
  · intro target htarget chosen hchosen ct hct' seed hseed
    have hlen := (encBound target.1 (h.keys target htarget).1 _).2 ct hct'
    have z := HG h time i D C rfl rfl target htarget chosen hchosen ct seed hlen hseed
    unfold ModLeveledGuessInput.componentCost
    apply z.trans
    have hz := (hgrowth (ModLeveledGuessInput.primitiveSize (m n) (K n) (L n))).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right
        (hdom (m n) (K n) (L n)) 1) d))
    change FG (ModLeveledGuessInput.primitiveSize (m n) (K n) (L n)) +
      2304 * (B + V n + _) ≤ _
    dsimp only [F, all, s, m, n, ModLeveledPrimitiveParameters.resourceSize] at hz parts ⊢
    omega

/-- One preprocessing polynomial simultaneously bounds the original game in either challenge
world. Each of the four component certificates states independent native time and workspace.
The two component-domain hypotheses bound those clocks on allocated seeds and carry the
original supported length and replay laws. -/
theorem exists_modLeveledGame_replay_bound_of_bounded_domains :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧
    ∀ (E : Scheme) (adv : Encryption.Adversary)
      (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
      (i D C qK qE qCh qGu K L V : ℕ → ℕ)
      (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (TC SC : (ℕ × List Bool) × List Bool → ℕ)
      (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (tK sK tE sE tCh sCh tGu sGu : ℕ → ℕ),
    let m := fun n => (⟨n, i n, D n, C n, qK n, qE n⟩ : ModLeveledPrimitiveParameters)
    ComputableInOWithOutput (fun x => evalK x.1 x.2) (encProd encUnary encBits)
      (encProd encBits encBits)
      TK SK →
    ComputableInOWithOutput (fun x => evalE x.1 x.2) encBitEncryptionSeed encBits TE SE →
    ComputableInOWithOutput (fun x => evalCh x.1 x.2) encChooseCoinsInput
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInOWithOutput (fun x => evalGu x.1 x.2) encGuessCoinsInput encBool TG SG →
    (∀ n, ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n)) →
    (∀ n (seed : List Bool), seed.length = qK n →
      TK (n, seed) ≤ tK n ∧ SK (n, seed) ≤ sK n) →
    (∀ n, ModLeveledGuessInput.ComponentBounds E adv (m n) (K n) (L n) (qCh n) (qGu n)
      (V n) (tCh n) (tE n) (tGu n) evalCh evalE TC TE TG) →
    (∀ n, ModLeveledGuessInput.ComponentBounds E adv (m n) (K n) (L n) (qCh n) (qGu n)
      (V n) (sCh n) (sE n) (sGu n) evalCh evalE SC SE SG) →
    ∀ world, ComputableInOWithOutput (fun a : ModLeveledAllocatedTape i D C qK qE qCh qGu =>
      modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world a.n a.tape)
      (encModLeveledAllocatedTape i D C qK qE qCh qGu) encBool
      (fun a => allocatedCost F true (m a.n) (qCh a.n) (qGu a.n) (K a.n) (L a.n) (V a.n)
        (tK a.n) (tE a.n) (tCh a.n) (tGu a.n))
      (fun a => allocatedCost F false (m a.n) (qCh a.n) (qGu a.n) (K a.n) (L a.n) (V a.n)
        (sK a.n) (sE a.n) (sCh a.n) (sGu a.n)) := by
  obtain ⟨P, Q, R, U, W, hP, hmP, hQ, hmQ, hR, hmR, hU, hW, raw⟩ := exists_replayCost
  obtain ⟨F, hF, major⟩ := exists_scalarCost_le P Q R U W hP hmP hQ hmQ hR hmR hU hW
  refine ⟨F, hF, ?_⟩
  intro E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V
    TK SK TE SE TC SC TG SG tK sK tE sE tCh sCh tGu sGu m hK hE hC hG hkey hkc ht hs world
  have hr := ((raw evalK evalE evalCh evalGu TK SK TE SE TC SC TG SG hK hE hC hG world).of_encIn_eq
    (encD := encModLeveledAllocatedTape i D C qK qE qCh qGu)
    toReplay (fun _ => rfl)).of_enc_eq
      (g := fun a => modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world
        a.n a.tape)
      (fun a => congrArg encBool (replay_prepare evalK evalE evalCh evalGu i D C qK qE qCh qGu
        world a.n a.tape).symm)
  exact hr.mono (66 + 256 + 2304)
    (fun a => major E adv evalK evalE evalCh i D C qK qE qCh qGu K L V world a true
      TK TE TC TG _ _ _ _ (hkey a.n) (fun seed hl => (hkc a.n seed hl).1) (ht a.n))
    (fun a => major E adv evalK evalE evalCh i D C qK qE qCh qGu K L V world a false
      SK SE SC SG _ _ _ _ (hkey a.n) (fun seed hl => (hkc a.n seed hl).2) (hs a.n))

-- The scalar estimate is mathematical: a bounded model may supply the intermediate support
-- facts. Its evaluators only need to agree with the native algorithm on the actual transcript.
private theorem exists_bounded_model (m : ModLeveledPrimitiveParameters) (qCh K L V : ℕ)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (keys : ∀ s : List Bool, s.length = m.keyCoins →
      (evalK m.n s).1.length ≤ K ∧ (evalK m.n s).2.length ≤ m.capacity) :
    ∃ (E : Scheme) (adv : Encryption.Adversary)
      (e : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (ch : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool),
      ProbComp.eval (E.keyGen m.n) = (BitString.uniformList m.keyCoins).map (evalK m.n) ∧
      ModLeveledGuessInput.ComponentLaws E adv m K L qCh V ch e ∧
      ∀ call, GameCall.outputBound evalK evalE evalCh K m.capacity L V call →
        GameCall.sameReply evalE e evalCh ch call := by
  let e := fun a s => (evalE a s).take L
  let ch : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool :=
    fun a s => ⟨(evalCh a s).toMessagePair, (evalCh a s).state.take V⟩
  let E : Scheme := {
    keyGen := fun n => evalK n <$> BitString.sampleList m.keyCoins
    encrypt := fun n pk b => e (n, pk, b) <$> BitString.sampleList m.encCoins
    decrypt := fun _ _ _ => false
    evaluate := fun _ _ _ _ => pure []
    permitted := fun _ _ => False }
  let adv : Encryption.Adversary := {
    choose := fun n pk => ch (n, pk) <$> BitString.sampleList qCh
    guess := fun _ _ _ => pure false }
  have keyLaw : ProbComp.eval (E.keyGen m.n) =
      (BitString.uniformList m.keyCoins).map (evalK m.n) := by
    simp only [E, ProbComp.eval_map, BitString.eval_sampleList]
  refine ⟨E, adv, e, ch, keyLaw, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k hk
    rw [keyLaw] at hk
    obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    exact keys s (BitString.mem_support_uniformList_iff.mp hs)
  · intro pk _ b
    simp only [E, ProbComp.eval_map, BitString.eval_sampleList, true_and, eq_self]
    intro ct hct
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hct
    exact List.length_take_le ..
  · intro artifact _
    simp only [adv, ProbComp.eval_map, BitString.eval_sampleList, true_and, eq_self]
    intro c hc
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
    exact List.length_take_le ..
  · intro call h
    cases call with
    | key | guess => trivial
    | encrypt a => exact (List.take_of_length_le h).symm
    | choose a => exact Encryption.ChoiceOut.ext rfl rfl (List.take_of_length_le h).symm

/-- Native time and independent workspace of the original modular game. At each allocated tape
the output lengths and component resource ceilings need only hold on its executed calls. The
preprocessing polynomial precedes all callbacks, resource functions and adversary bounds. -/
theorem exists_modLeveledGame_replay_bound :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧
    ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
      (i D C qK qE qCh qGu K L V : ℕ → ℕ)
      (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (TC SC : (ℕ × List Bool) × List Bool → ℕ)
      (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (tK sK tE sE tCh sCh tGu sGu : ℕ → ℕ),
    let m := fun n => (⟨n, i n, D n, C n, qK n, qE n⟩ : ModLeveledPrimitiveParameters)
    ComputableInOWithOutput (fun x => evalK x.1 x.2) (encProd encUnary encBits)
      (encProd encBits encBits)
      TK SK →
    ComputableInOWithOutput (fun x => evalE x.1 x.2) encBitEncryptionSeed encBits TE SE →
    ComputableInOWithOutput (fun x => evalCh x.1 x.2) encChooseCoinsInput
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInOWithOutput (fun x => evalGu x.1 x.2) encGuessCoinsInput encBool TG SG →
    (∀ world (a : ModLeveledAllocatedTape i D C qK qE qCh qGu),
      ∀ call ∈ replayCalls evalK evalE evalCh world (toReplay a),
      GameCall.outputBound evalK evalE evalCh (K a.n) (C a.n) (L a.n) (V a.n) call) →
    (∀ world (a : ModLeveledAllocatedTape i D C qK qE qCh qGu),
      ∀ call ∈ replayCalls evalK evalE evalCh world (ModLeveledAllocatedTape.toReplay a),
      GameCall.charge TK TE TC TG call ≤
        GameCall.ceiling (tK a.n) (tE a.n) (tCh a.n) (tGu a.n) call ∧
      GameCall.charge SK SE SC SG call ≤
        GameCall.ceiling (sK a.n) (sE a.n) (sCh a.n) (sGu a.n) call) →
    ∀ world, ComputableInOWithOutput (fun a : ModLeveledAllocatedTape i D C qK qE qCh qGu =>
      modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world a.n a.tape)
      (encModLeveledAllocatedTape i D C qK qE qCh qGu) encBool
      (fun a => allocatedCost F true (m a.n) (qCh a.n) (qGu a.n) (K a.n) (L a.n) (V a.n)
        (tK a.n) (tE a.n) (tCh a.n) (tGu a.n))
      (fun a => allocatedCost F false (m a.n) (qCh a.n) (qGu a.n) (K a.n) (L a.n) (V a.n)
        (sK a.n) (sE a.n) (sCh a.n) (sGu a.n)) := by
  obtain ⟨P, Q, R, U, W, hP, hmP, hQ, hmQ, hR, hmR, hU, hW, raw⟩ := exists_replayCost
  obtain ⟨F, hF, major⟩ := exists_scalarCost_le P Q R U W hP hmP hQ hmQ hR hmR hU hW
  refine ⟨F, hF, ?_⟩
  intro evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V
    TK SK TE SE TC SC TG SG tK sK tE sE tCh sCh tGu sGu m hK hE hC hG outputs clocks world
  have hr := ((raw evalK evalE evalCh evalGu TK SK TE SE TC SC TG SG hK hE hC hG world).of_encIn_eq
    (encD := encModLeveledAllocatedTape i D C qK qE qCh qGu)
    toReplay (fun _ => rfl)).of_enc_eq
      (g := fun a => modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world
        a.n a.tape)
      (fun a => congrArg encBool (replay_prepare evalK evalE evalCh evalGu i D C qK qE qCh qGu
        world a.n a.tape).symm)
  have run (a : ModLeveledAllocatedTape i D C qK qE qCh qGu) (time : Bool)
      (rk : ℕ × List Bool → ℕ) (re : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (rc : (ℕ × List Bool) × List Bool → ℕ) (rg : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (k e ch gu : ℕ) (hc : ∀ call ∈ replayCalls evalK evalE evalCh world (toReplay a),
        GameCall.charge rk re rc rg call ≤ GameCall.ceiling k e ch gu call) :
      replayCost evalK evalE evalCh rk re (choiceCost P Q R time evalK evalE rk re rc)
        (ModLeveledGuessInput.componentCost U W time evalCh evalE rc re rg) world (toReplay a) ≤
      (66 + 256 + 2304) * (allocatedCost F time (m a.n) (qCh a.n) (qGu a.n)
        (K a.n) (L a.n) (V a.n) k e ch gu + 1) := by
    let original := GameCall.charge rk re rc rg
    let capped := fun c => min (original c) (GameCall.ceiling k e ch gu c)
    have same := replayCost_congr_of_mem evalK evalE evalCh (r := original) (s := capped)
      P Q R U W time world (toReplay a) (fun c h => (Nat.min_eq_left (hc c h)).symm)
    have keySize := key_bounds_of_outputs evalK (outputs world) a.n
    obtain ⟨E, adv, enc, choose, keyLaw, laws, replies⟩ :=
      exists_bounded_model (m a.n) (qCh a.n) (K a.n) (L a.n) (V a.n) evalK evalE evalCh keySize
    have observed := replayCost_congr_of_replies evalK P Q R U W time world (toReplay a) capped
      (fun c hm => replies c (outputs world a c hm))
    apply same.le.trans (observed.le.trans ?_)
    apply major E adv evalK enc choose i D C qK qE qCh qGu K L V world a time
      (capped ∘ .key) (capped ∘ .encrypt) (capped ∘ .choose) (capped ∘ .guess)
      k e ch gu keyLaw (fun _ _ => Nat.min_le_right _ _)
    exact ⟨laws, fun _ _ _ _ => Nat.min_le_right _ _,
      fun _ _ _ _ _ => Nat.min_le_right _ _, fun _ _ _ _ _ _ => Nat.min_le_right _ _⟩
  exact hr.mono (66 + 256 + 2304)
    (fun a => run a true TK TE TC TG _ _ _ _ (fun c h => (clocks world a c h).1))
    (fun a => run a false SK SE SC SG _ _ _ _ (fun c h => (clocks world a c h).2))

private theorem exists_paid_of_run
    {E : Scheme} {adv : Encryption.Adversary}
    {evalK : ℕ → List Bool → List Bool × List Bool}
    {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool}
    {evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool}
    {i D C qK qE qCh qGu tp sp T S : ℕ → ℕ}
    (prep : ComputableInOWithOutput (sampleInput i D C qK qE qCh qGu) encUnary
      encModLeveledSamplerInput tp sp)
    (hr : ∀ world, ComputableInOWithOutput (fun a : ModLeveledAllocatedTape i D C qK qE qCh qGu =>
      modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world a.n a.tape)
      (encModLeveledAllocatedTape i D C qK qE qCh qGu) encBool (fun a => T a.n) (fun a => S a.n))
    (law : ∀ world n, ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (modLeveledAdversary E i D C adv) world n) =
      (BitString.uniformList (sampleInput i D C qK qE qCh qGu n).2).map
        (modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world n)) :
    ∃ (cp kp : ℕ) (P : Type) (_ : Finite P) (preparer : MultiTapeTM kp Bool P),
      (∀ n, preparer.ComputesInTimeAndSpace (encUnary n)
        (encModLeveledSamplerInput (sampleInput i D C qK qE qCh qGu n))
        (cp * (tp n + 1)) (cp * (sp n + 1))) ∧
      ∀ world, ∃ (cr kr : ℕ) (R : Type) (_ : Finite R) (replay : MultiTapeTM kr Bool R), ∀ n,
      let data := sampleInput i D C qK qE qCh qGu n
      let width := (delimit (encModLeveledGameParameters data.1)).length + data.2
      let time := 2 * (cp * (tp n + 1)) + 4 + 2 * (width + 1) + 4 + cr * (T n + 1)
      let replayCells := (kr + 2) * (2 * max (cr * (S n + 1)) (width + 2) + 1)
      let machine := sampleAndReplay preparer replay
      (∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom time (machine.initialConfig (encUnary n)))).support,
        final.tapes.state = none) ∧
      ProbComp.eval (machine.runClosed time (encUnary n)) =
        (ProbComp.eval (Encryption.game E.keyGen E.encrypt (modLeveledAdversary E i D C adv)
          world n)).map encBool ∧
      machine.toNTM.RunsInSpace (encUnary n)
        ((kr + 2 + kp + 2) * (2 * max (max (cp * (sp n + 1)) replayCells) (width + 2) + 1)) := by
  obtain ⟨cp, ⟨kp, P, hP, preparer, hprep⟩, _⟩ := prep
  refine ⟨cp, kp, P, hP, preparer, hprep, fun world => ?_⟩
  obtain ⟨cr, ⟨kr, R, hR, replay, hrun⟩, _⟩ := hr world
  refine ⟨cr, kr, R, hR, replay, fun n => ?_⟩
  have h := comp_pairSampler_of_computesInTimeAndSpace preparer replay
    (y := encModLeveledGameParameters (sampleInput i D C qK qE qCh qGu n).1)
    (budget := (sampleInput i D C qK qE qCh qGu n).2)
    (tr := cr * (T n + 1)) (sr := cr * (S n + 1))
    (f := fun tape => encBool
      (modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world n tape))
    (hprep n) (fun tape ht => hrun ⟨n, tape, ht⟩)
  exact ⟨h.1, h.2.1.trans (PMF.map_comp .. ▸ (law world n).symm ▸ rfl), h.2.2⟩

/-- Uniform paid machine realization of the original modular game. One primitive polynomial
works before choosing the evaluators, either world or the security parameter. The fixed
preparer and replay constants multiply their respective native bounds. Encryption multiplicity
appears in the time clock, while the workspace clock takes the peak component workspace. -/
theorem exists_modLeveledGameMachine_of_bounded_domains :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧
    ∀ (E : Scheme) (adv : Encryption.Adversary)
      (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
      (i D C qK qE qCh qGu K L V : ℕ → ℕ)
      (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (TC SC : (ℕ × List Bool) × List Bool → ℕ)
      (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (tK sK tE sE tCh sCh tGu sGu tp sp : ℕ → ℕ),
    let m := fun n => (⟨n, i n, D n, C n, qK n, qE n⟩ : ModLeveledPrimitiveParameters)
    ComputableInOWithOutput
      (sampleInput i D C qK qE qCh qGu) encUnary encModLeveledSamplerInput tp sp →
    ComputableInOWithOutput (fun x => evalK x.1 x.2) (encProd encUnary encBits)
      (encProd encBits encBits)
      TK SK →
    ComputableInOWithOutput (fun x => evalE x.1 x.2) encBitEncryptionSeed encBits TE SE →
    ComputableInOWithOutput (fun x => evalCh x.1 x.2) encChooseCoinsInput
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInOWithOutput (fun x => evalGu x.1 x.2) encGuessCoinsInput encBool TG SG →
    (∀ n, ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n)) →
    (∀ n (seed : List Bool), seed.length = qK n →
      TK (n, seed) ≤ tK n ∧ SK (n, seed) ≤ sK n) →
    (∀ n, ModLeveledGuessInput.ComponentBounds E adv (m n) (K n) (L n) (qCh n) (qGu n)
      (V n) (tCh n) (tE n) (tGu n) evalCh evalE TC TE TG) →
    (∀ n, ModLeveledGuessInput.ComponentBounds E adv (m n) (K n) (L n) (qCh n) (qGu n)
      (V n) (sCh n) (sE n) (sGu n) evalCh evalE SC SE SG) →
    (∀ n (state ct : List Bool), state.length ≤ V n → ct.length ≤ L n + 1 →
      ProbComp.eval (adv.guess n state ct) = (BitString.uniformList (qGu n)).map
        (evalGu (n, state, ct))) →
    ∃ (cp kp : ℕ) (P : Type) (_ : Finite P) (preparer : MultiTapeTM kp Bool P),
      (∀ n, preparer.ComputesInTimeAndSpace (encUnary n)
        (encModLeveledSamplerInput (sampleInput i D C qK qE qCh qGu n))
        (cp * (tp n + 1)) (cp * (sp n + 1))) ∧
      ∀ world, ∃ (cr kr : ℕ) (R : Type) (_ : Finite R) (replay : MultiTapeTM kr Bool R), ∀ n,
      let data := sampleInput i D C qK qE qCh qGu n
      let width := (delimit (encModLeveledGameParameters data.1)).length + data.2
      let replayTime := allocatedCost F true (m n) (qCh n) (qGu n) (K n) (L n) (V n)
        (tK n) (tE n) (tCh n) (tGu n)
      let replaySpace := allocatedCost F false (m n) (qCh n) (qGu n) (K n) (L n) (V n)
        (sK n) (sE n) (sCh n) (sGu n)
      let time := 2 * (cp * (tp n + 1)) + 4 + 2 * (width + 1) + 4 + cr * (replayTime + 1)
      let replayCells := (kr + 2) * (2 * max (cr * (replaySpace + 1)) (width + 2) + 1)
      let machine := sampleAndReplay preparer replay
      (∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom time (machine.initialConfig (encUnary n)))).support,
        final.tapes.state = none) ∧
      ProbComp.eval (machine.runClosed time (encUnary n)) =
        (ProbComp.eval (Encryption.game E.keyGen E.encrypt (modLeveledAdversary E i D C adv)
          world n)).map encBool ∧
      machine.toNTM.RunsInSpace (encUnary n)
        ((kr + 2 + kp + 2) * (2 * max (max (cp * (sp n + 1)) replayCells) (width + 2) + 1)) := by
  obtain ⟨F, hF, replayBound⟩ := exists_modLeveledGame_replay_bound_of_bounded_domains
  refine ⟨F, hF, ?_⟩
  intro E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V TK SK TE SE TC SC TG SG
    tK sK tE sE tCh sCh tGu sGu tp sp m prep key encrypt choose guess keyLaw keyClock
    timeBounds spaceBounds guessLaw
  have hr := replayBound E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V
    TK SK TE SE TC SC TG SG tK sK tE sE tCh sCh tGu sGu key encrypt choose guess
    keyLaw keyClock timeBounds spaceBounds
  apply exists_paid_of_run prep hr
  intro world n
  have h := timeBounds n
  exact eval_game_modLeveledAdversary_eq_map_coins E adv evalK evalE evalCh evalGu
    i D C qK qE qCh qGu world n (K n) (keyLaw n) h.keys h.encrypt h.choose (guessLaw n)

/-- A single paid preparer and two finite replay machines realize the original modular game
at native time and workspace ceilings over actual callback arguments in each world. Its
component sampler identities and output-size bounds also concern only reached calls.
The workspace claim covers every prefix of preparation, sampling and replay. -/
theorem exists_modLeveledGameMachine_of_component_clocks :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧
    ∀ (E : Scheme) (adv : Encryption.Adversary)
      (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
      (i D C qK qE qCh qGu K L V : ℕ → ℕ)
      (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (TC SC : (ℕ × List Bool) × List Bool → ℕ)
      (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (tK sK tE sE tCh sCh tGu sGu tp sp : ℕ → ℕ),
    let m := fun n => (⟨n, i n, D n, C n, qK n, qE n⟩ : ModLeveledPrimitiveParameters)
    ComputableInOWithOutput
      (sampleInput i D C qK qE qCh qGu) encUnary encModLeveledSamplerInput tp sp →
    ComputableInOWithOutput (fun x => evalK x.1 x.2) (encProd encUnary encBits)
      (encProd encBits encBits)
      TK SK →
    ComputableInOWithOutput (fun x => evalE x.1 x.2) encBitEncryptionSeed encBits TE SE →
    ComputableInOWithOutput (fun x => evalCh x.1 x.2) encChooseCoinsInput
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInOWithOutput (fun x => evalGu x.1 x.2) encGuessCoinsInput encBool TG SG →
    (∀ world (a : ModLeveledAllocatedTape i D C qK qE qCh qGu),
      ∀ call ∈ replayCalls evalK evalE evalCh world (ModLeveledAllocatedTape.toReplay a),
      GameCall.outputBound evalK evalE evalCh (K a.n) (C a.n) (L a.n) (V a.n) call) →
    (∀ world (a : ModLeveledAllocatedTape i D C qK qE qCh qGu),
      ∀ call ∈ replayCalls evalK evalE evalCh world (ModLeveledAllocatedTape.toReplay a),
      GameCall.charge TK TE TC TG call ≤
        GameCall.ceiling (tK a.n) (tE a.n) (tCh a.n) (tGu a.n) call ∧
      GameCall.charge SK SE SC SG call ≤
        GameCall.ceiling (sK a.n) (sE a.n) (sCh a.n) (sGu a.n) call) →
    (∀ world (a : ModLeveledAllocatedTape i D C qK qE qCh qGu),
      ∀ call ∈ replayCalls evalK evalE evalCh world (ModLeveledAllocatedTape.toReplay a),
      GameCall.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu call) →
    ∃ (cp kp : ℕ) (P : Type) (_ : Finite P) (preparer : MultiTapeTM kp Bool P),
      (∀ n, preparer.ComputesInTimeAndSpace (encUnary n)
        (encModLeveledSamplerInput (sampleInput i D C qK qE qCh qGu n))
        (cp * (tp n + 1)) (cp * (sp n + 1))) ∧
      ∀ world, ∃ (cr kr : ℕ) (R : Type) (_ : Finite R) (replay : MultiTapeTM kr Bool R), ∀ n,
      let data := sampleInput i D C qK qE qCh qGu n
      let width := (delimit (encModLeveledGameParameters data.1)).length + data.2
      let replayTime := allocatedCost F true (m n) (qCh n) (qGu n) (K n) (L n) (V n)
        (tK n) (tE n) (tCh n) (tGu n)
      let replaySpace := allocatedCost F false (m n) (qCh n) (qGu n) (K n) (L n) (V n)
        (sK n) (sE n) (sCh n) (sGu n)
      let time := 2 * (cp * (tp n + 1)) + 4 + 2 * (width + 1) + 4 + cr * (replayTime + 1)
      let replayCells := (kr + 2) * (2 * max (cr * (replaySpace + 1)) (width + 2) + 1)
      let machine := sampleAndReplay preparer replay
      (∀ final ∈ (ProbComp.eval
        (machine.runClosedConfigFrom time (machine.initialConfig (encUnary n)))).support,
        final.tapes.state = none) ∧
      ProbComp.eval (machine.runClosed time (encUnary n)) =
        (ProbComp.eval (Encryption.game E.keyGen E.encrypt (modLeveledAdversary E i D C adv)
          world n)).map encBool ∧
      machine.toNTM.RunsInSpace (encUnary n)
        ((kr + 2 + kp + 2) * (2 * max (max (cp * (sp n + 1)) replayCells) (width + 2) + 1)) := by
  obtain ⟨F, hF, replayBound⟩ := exists_modLeveledGame_replay_bound
  refine ⟨F, hF, ?_⟩
  intro E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V TK SK TE SE TC SC TG SG
    tK sK tE sE tCh sCh tGu sGu tp sp m prep key encrypt choose guess outputs clocks sampler
  have hr := replayBound evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V
    TK SK TE SE TC SC TG SG tK sK tE sE tCh sCh tGu sGu key encrypt choose guess
    outputs clocks
  apply exists_paid_of_run prep hr
  intro world n
  apply eval_game_eq_map_of_participating E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu
    world n (fun seed hs => (key_bounds_of_outputs evalK (outputs world) n seed hs).2)
  exact fun tape ht => sampler world ⟨n, tape, ht⟩

end Cslib.Crypto.Homomorphic.Leveled
