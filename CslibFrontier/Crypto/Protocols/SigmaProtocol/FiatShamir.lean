/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Identification
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Languages.Probabilistic.Forking
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.SuppCases

/-!
# Fiat–Shamir signatures

The Fiat–Shamir transform ([BonehShoup2023], Section 19.6.1) turns a Sigma protocol into a
signature scheme in the random-oracle model: to sign `m`, the prover commits to `t`, takes the
challenge `c := H(m, t)` and responds with `z`; the signature `(t, z)` verifies when
`(t, H(m, t), z)` is an accepting conversation.

The implementation permits an injective representation `hashPoint : (M × T) ↪ Query` and hashes
`hashPoint (m, t)`. Every `Query`, including points outside this image, is retained in the same
oracle table and charged to the hash-call budget. There is no image-membership test or decoder.
This representation generalization is original; the identity embedding recovers the typed model.

Honest signatures verify (`fiatShamir_correct`). With special soundness, special HVZK and
`δ`-unpredictable commitments ([BonehShoup2023], Definition 19.7), a forger making at most `Qs`
signing calls and `Qro` hash calls wins the random-oracle EUF-CMA experiment with probability `ε`
bounded by

`ε ≤ Qs · (Qs + Qro) · δ + (Qro + 1) / N + √((Qro + 1) · ε')`,

where `N` is the number of challenges and `ε'` the success probability of an explicit adversary
in the one-way game for the key generator (`succProbability_eufCmaGame_le`). This is the
bound (19.21) stated after [BonehShoup2023], Theorem 19.16, with `Qs · (Qs + Qro) · δ` in place of
the slightly larger `Qs · (Qs + Qro + 1) · δ`, for one instance. It is a step toward
Theorem 19.16, not the cited result: the book's adversary in (19.21) is efficient, running in
about twice the forger's time, while nothing here certifies the reduction as efficient. The
asymptotic theorem for a generic Sigma protocol is open (#5293). For Schnorr signatures it is
`PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme`, which reaches this bound
through a word instance and the certified forking adversary `schnorrForkingAdversary`.

The proof follows [BonehShoup2023], Theorems 19.7 and 19.16, with the general forking lemma of
[BellareNeven2006] in place of the reduction through impersonation:

1. The signer is replaced by one that programs the oracle at `hashPoint (m, t)` with a fresh
   challenge.
   The two agree until the signer's commitment hits a point already in the oracle's table, which
   has probability at most `Qs · (Qs + Qro) · δ`
   (`RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_of_isQueryBounded`).
2. Special HVZK replaces the programming signer by the simulator, which needs no witness.
3. The simulated transcripts are drawn in advance, one per call
   (`OracleComp.IsQueryBounded.run_interpret_presample`).
4. The result is a program over the hash oracle alone, with explicit coins
   (`FiatShamir.forkingProgram`), that names the hash query of the forgery whenever the forger
   wins. It is the shared forking reduction `ForkingReduction.program` for the signer
   `FiatShamir.signer` and the final check `FiatShamir.check`. The forking lemma
   (`ForkingReduction.toReal_le_add_sqrt_fork_of_le`) and special soundness turn it into the
   one-way adversary `FiatShamir.reduction`.

These are exact probability laws for one Sigma protocol, key generator and forger; there is no
efficiency claim (#5293). The forger has explicit coins, so the reduction can rerun it.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamir`: the Fiat–Shamir signature scheme.
* `Cslib.Crypto.Protocols.SigmaProtocol.FiatShamir.signer`,
  `Cslib.Crypto.Protocols.SigmaProtocol.FiatShamir.check`: signing from simulated transcripts and
  the final verification, as inputs to the shared forking reduction.
* `Cslib.Crypto.Protocols.SigmaProtocol.FiatShamir.forkingProgram`: the forger with simulated
  signing, as a program over the hash oracle.
* `Cslib.Crypto.Protocols.SigmaProtocol.FiatShamir.reduction`: the one-way adversary.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamir_correct`: honest signatures verify.

## Step toward Theorem 19.16

* `Cslib.Crypto.Protocols.SigmaProtocol.succProbability_eufCmaGame_le`: the concrete
  random-oracle bound (19.21) for one instance with an exact `SpecialHVZK` simulator.
* `Cslib.Crypto.Protocols.SigmaProtocol.succProbability_eufCmaGame_le_fork_of_closeTo`:
  forking-event bound prior to witness extraction, bounding `eufCmaGame` by any upper bound on
  the fork probability of `FiatShamir.forkingProgram`.
* `Cslib.Crypto.Protocols.SigmaProtocol.succProbability_eufCmaGame_le_of_closeTo`: the concrete
  bound (19.21) targeting any simulator whose simulated conversations are within `δsim` of the
  `SpecialHVZK` simulator (`CloseTo`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 19.6.1.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems*][FiatShamir1986].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability OracleComp ROMSignature

variable {X Y T C Z M Query : Type}
variable (hashPoint : (M × T) ↪ Query)

/-- The Fiat–Shamir signature scheme ([BonehShoup2023], Section 19.6.1): the public key is the
statement and the secret key the witness-statement pair. To sign `m`, commit to `t`, query the
oracle at `hashPoint (m, t)` for the challenge and respond; a signature `(t, z)` verifies when
`(t, H(hashPoint (m, t)), z)` is accepting. Arbitrary other `Query` points remain available to the
forger in the same random oracle. -/
noncomputable def fiatShamir (P : SigmaProtocol X Y T C Z) (keyGen : PMF (X × Y)) :
    Scheme Y (X × Y) M (T × Z) Query C where
  keyGen := keyGen.map fun key => (key.2, key)
  SignCoins := T × P.State
  signCoins sk _ := P.commit sk.1 sk.2
  sign sk m coins := (fun c => (coins.1, P.respond sk.1 sk.2 coins.2 c)) <$>
    OracleComp.query (spec := fun _ : Query => C) (hashPoint (m, coins.1))
  verify y m σ := (fun c => P.verify y σ.1 c σ.2) <$>
    OracleComp.query (spec := fun _ : Query => C) (hashPoint (m, σ.1))

variable [DecidableEq M] [DecidableEq Query] [Fintype C] [Nonempty C]

omit [DecidableEq M] in
/-- **Correctness** of Fiat–Shamir signatures: with a complete Sigma protocol and keys in the
relation, every honest signature verifies. -/
theorem fiatShamir_correct {P : SigmaProtocol X Y T C Z} {keyGen : PMF (X × Y)}
    {R : X → Y → Prop} (hP : P.Complete R) (hkey : ∀ key ∈ keyGen.support, R key.1 key.2) :
    (fiatShamir hashPoint P keyGen).Correct := by
  intro _ hkeys m coins hcoins _ _ hsigned _ hverified
  supp_cases hkeys [fiatShamir] with ⟨key, hmem, rfl⟩
  supp_cases hsigned [fiatShamir, interpret_map, interpret_query, StateT.run_map] with
    ⟨⟨c, cache₁⟩, hr, rfl⟩
  supp_cases hverified [fiatShamir, interpret_map, interpret_query, StateT.run_map] with
    ⟨r', hr', rfl⟩
  dsimp only [oracle, StateT.run] at hr
  change r' ∈ (oracle C (hashPoint (m, coins.1)) cache₁).support at hr'
  supp_cases hr'
    [oracle, memoize_of_some _ _ _ _ (RandomOracle.mem_support_memoize_lookup _ _ hr).1]
  exact hP.accepts_of_mem_support_commit (hkey key hmem) hcoins c

/-! ### The reduction -/

namespace FiatShamir

/-- The final check on a forgery `(m, (t, z))` against the statement `y`: its point is
`hashPoint (m, t)`, and it wins when `(t, c, z)` is accepting and `m` was never signed. -/
def check (P : SigmaProtocol X Y T C Z) (y : Y) : ForkingReduction.Check M T C Z Query M where
  point m t := hashPoint (m, t)
  accepts _ t c z := P.verify y t c z
  fresh m _ signed := !signed.contains m

variable [Nonempty T] [Nonempty Z]

/-- Signing without the witness, from one simulated transcript `(t, c, z)` per call: a signing
call on `m` returns `(t, z)`, programs the oracle at `hashPoint (m, t)` with `c` and logs `m`. -/
noncomputable def signer :
    ForkingReduction.Signer M (T × Z) Query C M (T × C × Z) where
  fallback := Classical.arbitrary _
  step := fun (t, c, z) m => ((t, z), some (hashPoint (m, t), c, m))

/-- The forger, with simulated signing, as a program over the hash oracle with explicit coins: the
statement, the forger's coins and the simulated transcripts. It names the query of the forgery's
point when the forger wins. -/
noncomputable def forkingProgram (P : SigmaProtocol X Y T C Z)
    (A : Forger Y M (T × Z) Query C) (s : Y × A.Coins × List (T × C × Z)) :
    OracleComp (fun _ : Query => C) (Option ℕ × ForkingReduction.Outcome M T C Z) :=
  let (y, coins, transcripts) := s
  ForkingReduction.program (signer hashPoint) (check hashPoint P y) (A.forge y coins) transcripts

/-- The coins of the forking program for the statement `y`: the forger's coins and `Q` simulated
transcripts. -/
noncomputable def coins (simulate : Y → C → PMF (T × Z)) (A : Forger Y M (T × Z) Query C)
    (Q : ℕ) (y : Y) : PMF (Y × A.Coins × List (T × C × Z)) := do
  let s ← A.coins
  let transcripts ← (PMF.iid (simulateConversation simulate y) Q).map List.ofFn
  return (y, s, transcripts)

variable [DecidableEq C]

/-- **The one-way adversary** built from a forger making at most `Qs` signing and `Qro` hash
calls: draw one simulated transcript per call, fork the forking program with the `Qro + 1`
answers of its hash oracle, and extract a witness from the two forgeries. A failed fork returns
the supplied `fallback`; this value need not satisfy the witness relation. -/
noncomputable def reduction (P : SigmaProtocol X Y T C Z)
    (simulate : Y → C → PMF (T × Z)) (extract : Y → T → C → Z → C → Z → X)
    (fallback : X) (A : Forger Y M (T × Z) Query C) (Qs Qro : ℕ) (y : Y) : PMF X :=
  (Forking.fork (coins simulate A (Qs + Qro) y)
    (forkingAlgorithm (Classical.arbitrary C) (Qro + 1) (forkingProgram hashPoint P A))).map fun
      result =>
      match result with
      | none => fallback
      | some (_, ((_, outcome), _), ((_, outcome'), _)) =>
        extract y outcome.commitment outcome.challenge outcome.response outcome'.challenge
          outcome'.response

end FiatShamir

/-! ### Game hops -/

/-- The EUF-CMA experiment for Fiat–Shamir signatures, with the final verification unfolded. -/
private theorem eufCmaGame_fiatShamir (P : SigmaProtocol X Y T C Z) (keyGen : PMF (X × Y))
    (A : Forger Y M (T × Z) Query C) :
    eufCmaGame (fiatShamir hashPoint P keyGen) A = keyGen.bind fun key => A.coins.bind fun s =>
      ((interpret (handler (fiatShamir hashPoint P keyGen) key) (A.forge key.2 s)).run ([],
        [])).bind
        (ForkingReduction.finishGame (FiatShamir.check hashPoint P key.2)) := by
  simp only [eufCmaGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [show (fiatShamir hashPoint P keyGen).keyGen = keyGen.map fun key => (key.2, key) from rfl,
    PMF.bind_map]
  refine congrArg keyGen.bind (funext fun key => congrArg A.coins.bind (funext fun s =>
    congrArg (PMF.bind _) (funext fun _ => ?_)))
  simp only [fiatShamir, ForkingReduction.finishGame, FiatShamir.check, interpret_map,
    interpret_query, StateT.run_map, PMF.monad_map_eq_map, PMF.bind_map]
  rfl

omit [DecidableEq M] in
private theorem handler_fiatShamir_eq_lazyProgramHandler (P : SigmaProtocol X Y T C Z)
    (keyGen : PMF (X × Y)) (key : X × Y) :
    handler (fiatShamir hashPoint P keyGen) key =
      RandomOracle.lazyProgramHandler (Reply := fun _ : M => T × Z)
        (PMF.uniformOfFintype C) (fun _ : M => true) (fun _ h _ => Bool.noConfusion h)
        (fun _ => P.commit key.1 key.2) (fun m ts => hashPoint (m, ts.1))
        (fun m ts c signed => ((ts.1, P.respond key.1 key.2 ts.2 c), m :: signed)) := by
  funext q ⟨cache, signed⟩
  cases q with
  | inl _ =>
    simp only [pmf_norm, handler, fiatShamir, RandomOracle.lazyProgramHandler, ↓reduceDIte,
      interpret_map, interpret_query, StateT.run_map, oracle]
    rfl
  | inr _ =>
    simp only [pmf_norm, handler, RandomOracle.lazyProgramHandler, oracle]
    exact (PMF.bind_pure_comp _ _).symm

omit [DecidableEq M] in
/-- Under special HVZK, the overwrite signer equals the game signer of
`FiatShamir.signer` on a simulated transcript. -/
private theorem overwriteProgramHandler_eq_gameHandler [Nonempty T] [Nonempty Z]
    {P : SigmaProtocol X Y T C Z} {R : X → Y → Prop} {simulate : Y → C → PMF (T × Z)}
    (hzk : P.SpecialHVZK R simulate) {key : X × Y} (hkey : R key.1 key.2) :
    RandomOracle.overwriteProgramHandler (Reply := fun _ : M => T × Z)
        (PMF.uniformOfFintype C) (fun _ : M => true) (fun _ h _ => Bool.noConfusion h)
        (fun _ => P.commit key.1 key.2) (fun m ts => hashPoint (m, ts.1))
        (fun m ts c signed => ((ts.1, P.respond key.1 key.2 ts.2 c), m :: signed)) =
      fun q st => (simulateConversation simulate key.2).bind fun v =>
        ForkingReduction.gameHandler (FiatShamir.signer hashPoint) v q st := by
  funext q ⟨cache, signed⟩
  cases q with
  | inl _ =>
    simp only [pmf_norm, RandomOracle.overwriteProgramHandler, ↓reduceDIte,
      ForkingReduction.gameHandler, FiatShamir.signer, ForkingReduction.recordGame,
      simulateConversation, hzk.transcript_eq key.1 key.2 hkey, SigmaProtocol.transcript]
    rw [PMF.bind_comm]
  | inr _ => simp only [RandomOracle.overwriteProgramHandler, ForkingReduction.gameHandler,
      PMF.bind_const, oracle]

/-! ### The reduction simulates the game -/

namespace FiatShamir

omit [DecidableEq Query] [Fintype C] in
/-- A forgery at a point programmed by a signing call on `m` is a forgery on `m`, which is then
signed, so it does not win. -/
theorem rejectsProgrammed [Nonempty T] [Nonempty Z] (P : SigmaProtocol X Y T C Z) (y : Y) :
    ForkingReduction.RejectsProgrammed (signer (Z := Z) hashPoint) (check hashPoint P y) := by
  intro s q x c l hr m t log hpt hl
  simp only [signer, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, -, rfl⟩ := hr
  simp only [check, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hpt ⊢
  simp [hpt.1 ▸ hl]

variable [Nonempty T] [Nonempty Z]

/-- **The game hops** for one key and one choice of the forger's coins: the experiment wins at
most as often as the forking program, with presampled transcripts, plus `Qs · (Qs + Qro) · δ`. -/
private theorem run_bind_finishGame_le {P : SigmaProtocol X Y T C Z} {keyGen : PMF (X × Y)}
    {R : X → Y → Prop} {simulate : Y → C → PMF (T × Z)} (hzk : P.SpecialHVZK R simulate)
    {key : X × Y} (hkey : R key.1 key.2) {δ : ENNReal}
    (hcommit : ∀ t, (P.commit key.1 key.2).map Prod.fst t ≤ δ)
    (A : Forger Y M (T × Z) Query C) {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (c : A.Coins) :
    ((interpret (handler (fiatShamir hashPoint P keyGen) key) (A.forge key.2 c)).run ([], [])).bind
        (ForkingReduction.finishGame (check hashPoint P key.2)) true ≤
      ((PMF.iid (simulateConversation simulate key.2) (Qs + Qro)).map List.ofFn).bind (fun trs =>
        ((interpret countingUniform (forkingProgram hashPoint P A (key.2, c, trs))).run 0).map
          fun ((_, outcome), _) => outcome.won) true + (Qs * (Qs + Qro) : ℕ) * δ := by
  have hrhs := congrArg (fun h => ((interpret h (A.forge key.2 c)).run ([], [])).bind
      (ForkingReduction.finishGame (check hashPoint P key.2)))
    (overwriteProgramHandler_eq_gameHandler hashPoint hzk hkey)
  rw [← (hA.isQueryBounded key.2 c).run_interpret_presample (simulateConversation simulate key.2)
      (signer hashPoint).fallback (ForkingReduction.gameHandler (signer hashPoint)) ([], []),
    PMF.bind_bind] at hrhs
  rw [handler_fiatShamir_eq_lazyProgramHandler]
  refine le_trans ?_ (le_of_eq (congrArg (· + (Qs * (Qs + Qro) : ℕ) * δ)
    (congrArg (fun p : PMF Bool => p true) (hrhs.trans (congrArg (PMF.bind _) <| funext fun _ => by
      rw [PMF.bind_map, forkingProgram, ForkingReduction.map_run_program]
      rfl)))))
  ro_reprogram using [
    fun _ _ => RandomOracle.map_comp_apply_le_of_injective
      (fun _ _ h => (Prod.mk.inj (hashPoint.injective h)).2) hcommit,
    (hA key.2 c).1.of_le fun q => by cases q <;> rfl, hA.isQueryBounded key.2 c]

variable [DecidableEq C]

/-- **Extraction from a successful fork.** Both runs of a successful fork name the same query,
for the same point, answered with two different challenges, and both forgeries are accepting;
special soundness turns them into a witness. -/
private theorem fork_le_oneWayGame {P : SigmaProtocol X Y T C Z}
    {keyGen : PMF (X × Y)} {R : X → Y → Prop} [∀ x y, Decidable (R x y)]
    {extract : Y → T → C → Z → C → Z → X} (hsound : P.SpecialSoundOn keyGen R extract)
    (simulate : Y → C → PMF (T × Z)) (fallback : X)
    (A : Forger Y M (T × Z) Query C) (Qs Qro : ℕ) :
    (Forking.fork (keyGen.bind fun key => coins simulate A (Qs + Qro) key.2)
        (forkingAlgorithm (Classical.arbitrary C) (Qro + 1) (forkingProgram hashPoint P A))).map
          Option.isSome true ≤
      oneWayGame keyGen R (reduction hashPoint P simulate extract fallback A Qs Qro) true := by
  have hfork : Forking.fork (keyGen.bind fun key => coins simulate A (Qs + Qro) key.2)
      (forkingAlgorithm (Classical.arbitrary C) (Qro + 1) (forkingProgram hashPoint P A)) =
      keyGen.bind fun key => Forking.fork (coins simulate A (Qs + Qro) key.2)
        (forkingAlgorithm (Classical.arbitrary C) (Qro + 1) (forkingProgram hashPoint P A)) := by
    simp only [Forking.fork, PMF.monad_bind_eq_bind, PMF.bind_bind]
  rw [hfork, PMF.map_bind]
  simp only [pmf_norm, oneWayGame, reduction]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun key hkey => ?_
  rw [← PMF.bind_pure_comp]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun result hresult => ?_
  rcases result with _ | ⟨j, ⟨⟨_, outcome⟩, _⟩, ⟨⟨_, outcome'⟩, _⟩⟩
  · simp
  · obtain ⟨s, hs, hpt, hne, hv, hv'⟩ := ForkingReduction.exists_of_mem_support_fork
      (first := coins simulate A (Qs + Qro) key.2) (signer hashPoint)
      (fun s => check hashPoint P s.1) (fun _ => rejectsProgrammed hashPoint P _)
      (fun s => A.forge s.1 s.2.1) (fun s => s.2.2) hresult
    supp_cases hs [coins]
    have ht : outcome.commitment = outcome'.commitment :=
      congrArg Prod.snd (hashPoint.injective hpt)
    simp [hsound key hkey outcome.commitment outcome.challenge outcome.response
      outcome'.challenge outcome'.response hne hv (by rwa [ht])]

end FiatShamir

section

open FiatShamir
open scoped ENNReal NNReal

/-- Concrete forking-event bound for `succProbability_eufCmaGame_le_of_closeTo` prior to witness
extraction: any `ℝ≥0∞` upper bound `succ ≠ ⊤` on the fork probability of
`FiatShamir.forkingProgram` bounds `eufCmaGame` with the same simulation and commitment errors. -/
theorem succProbability_eufCmaGame_le_fork_of_closeTo [Nonempty T] [Nonempty Z] [DecidableEq C]
    {P : SigmaProtocol X Y T C Z} {keyGen : PMF (X × Y)} {R : X → Y → Prop}
    {simulate simulate' : Y → C → PMF (T × Z)} {δ δsim : ℝ≥0}
    (hkey : ∀ key ∈ keyGen.support, R key.1 key.2)
    (hzk : P.SpecialHVZK R simulate)
    (hclose : ∀ key ∈ keyGen.support,
      CloseTo (simulateConversation simulate key.2) (simulateConversation simulate' key.2)
        (δsim : ℝ≥0∞))
    (hcommit : ∀ key ∈ keyGen.support, ∀ t, (P.commit key.1 key.2).map Prod.fst t ≤ δ)
    (A : Forger Y M (T × Z) Query C) {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    {succ : ℝ≥0∞} (hsucc : succ ≠ ⊤)
    (hfork : (Forking.fork (keyGen.bind fun key => coins simulate' A (Qs + Qro) key.2)
      (forkingAlgorithm (Classical.arbitrary C) (Qro + 1)
        (forkingProgram hashPoint P A))).map Option.isSome true ≤ succ) :
    (Game.succProbability (eufCmaGame (fiatShamir hashPoint P keyGen) A) : ℝ) ≤
      Qs * (Qs + Qro) * δ + (Qs + Qro) * δsim + (Qro + 1) / Fintype.card C +
        √((Qro + 1) * succ.toReal) := by
  classical
  set first := keyGen.bind fun key => coins simulate' A (Qs + Qro) key.2 with hfirst
  let err₁ : ENNReal := (Qs * (Qs + Qro) : ℕ) * (δ : ENNReal)
  let err₂ : ENNReal := (Qs + Qro : ℕ) * (δsim : ENNReal)
  have hA' : eufCmaGame (fiatShamir hashPoint P keyGen) A true ≤
      first.bind (fun s => ((interpret countingUniform (forkingProgram hashPoint P A s)).run 0).map
        fun ((_, outcome), _) => outcome.won) true + (err₁ + err₂) := by
    rw [eufCmaGame_fiatShamir hashPoint, hfirst]
    simp only [coins, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_apply_le_add_const_on_support _ _ fun key hkey' =>
      Probability.PMF.bind_apply_le_add_const_on_support _ _ fun c _ => ?_
    have hrun := run_bind_finishGame_le hashPoint (keyGen := keyGen) hzk (hkey key hkey')
      (hcommit key hkey') A hA c
    have hsim := (((hclose key hkey').iid (Qs + Qro)).map List.ofFn).bind_left
      (fun trs => ((interpret countingUniform
        (forkingProgram hashPoint P A (key.2, c, trs))).run 0).map
        fun ((_, outcome), _) => outcome.won) {true}
    simp only [PMF.toOuterMeasure_apply_singleton] at hsim
    calc
      ((interpret (handler (fiatShamir hashPoint P keyGen) key) (A.forge key.2 c)).run ([],
          [])).bind (ForkingReduction.finishGame (check hashPoint P key.2)) true ≤
        ((PMF.iid (simulateConversation simulate key.2) (Qs + Qro)).map List.ofFn).bind (fun trs =>
          ((interpret countingUniform (forkingProgram hashPoint P A (key.2, c, trs))).run 0).map
            fun ((_, outcome), _) => outcome.won) true + err₁ := hrun
      _ ≤ (((PMF.iid (simulateConversation simulate' key.2) (Qs + Qro)).map List.ofFn).bind
            (fun trs => ((interpret countingUniform
              (forkingProgram hashPoint P A (key.2, c, trs))).run 0).map
              fun ((_, outcome), _) => outcome.won) true + err₂) + err₁ :=
        add_le_add_left hsim err₁
      _ = _ := by rw [add_assoc, add_comm err₂ err₁]
  have h := ForkingReduction.toReal_le_add_sqrt_fork_of_le first (signer hashPoint)
    (fun s => check hashPoint P s.1) (fun _ => rejectsProgrammed hashPoint P _)
    (fun s => A.forge s.1 s.2.1) (fun s => s.2.2) (fun s => (hA s.1 s.2.1).2) (by finiteness) hA'
    hfork hsucc
  dsimp only [err₁, err₂] at h
  ennreal_to_real at h
  rw [Game.coe_succProbability]
  push_cast at h ⊢
  linarith

/-- Concrete bound (19.21) for one Sigma protocol, key generator and forger, targeting an alternate
simulator `simulate'` whose simulated conversations are within `δsim` in statistical distance
(`CloseTo`) of the exact `SpecialHVZK` simulator `simulate`. A step toward [BonehShoup2023],
Theorem 19.16, not the cited result (proved via [BellareNeven2006], Lemma 1). Replacing `simulate`
by `simulate'` adds `(Qs + Qro) · δsim` outside the square-root forking term. -/
theorem succProbability_eufCmaGame_le_of_closeTo [Nonempty T] [Nonempty Z] [DecidableEq C]
    {P : SigmaProtocol X Y T C Z} {keyGen : PMF (X × Y)} {R : X → Y → Prop}
    [∀ x y, Decidable (R x y)] {extract : Y → T → C → Z → C → Z → X}
    {simulate simulate' : Y → C → PMF (T × Z)} {δ δsim : ℝ≥0}
    (hkey : ∀ key ∈ keyGen.support, R key.1 key.2) (hsound : P.SpecialSoundOn keyGen R extract)
    (hzk : P.SpecialHVZK R simulate)
    (hclose : ∀ key ∈ keyGen.support,
      CloseTo (simulateConversation simulate key.2) (simulateConversation simulate' key.2)
        (δsim : ℝ≥0∞))
    (hcommit : ∀ key ∈ keyGen.support, ∀ t, (P.commit key.1 key.2).map Prod.fst t ≤ δ)
    (fallback : X) (A : Forger Y M (T × Z) Query C)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (eufCmaGame (fiatShamir hashPoint P keyGen) A) : ℝ) ≤
      Qs * (Qs + Qro) * δ + (Qs + Qro) * δsim + (Qro + 1) / Fintype.card C +
        √((Qro + 1) * Game.succProbability
          (oneWayGame keyGen R (reduction hashPoint P simulate' extract fallback A Qs Qro))) := by
  simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using
    succProbability_eufCmaGame_le_fork_of_closeTo hashPoint hkey hzk hclose hcommit A hA
      (PMF.apply_ne_top _ _) (fork_le_oneWayGame (P := P) hashPoint hsound simulate' fallback A
        Qs Qro)

/-- Concrete bound (19.21) for one Sigma protocol, key generator and forger, a step toward
[BonehShoup2023], Theorem 19.16, not the cited result (proved via [BellareNeven2006], Lemma 1).
Let the Sigma protocol be special sound on the generated keys with extractor `extract`, special
HVZK with simulator `simulate`, and have `δ`-unpredictable commitments, and let the key generator
produce pairs in the relation. A forger making at most `Qs`
signing calls and `Qro` hash calls wins the random-oracle EUF-CMA experiment with probability at
most `Qs · (Qs + Qro) · δ + (Qro + 1) / N + √((Qro + 1) · ε')`, where `N` is the number of
challenges and `ε'` is the probability that the reduction outputs a witness for a generated
statement. The signer and final verifier use `hashPoint (m, t)`, while `Qro` counts all adversary
hash calls, including queries outside the embedding's image. The bound holds for every supplied
failure output `fallback`; no correctness assumption is made about that output.

The book's (19.21) has an efficient one-way adversary, running in about twice the forger's time,
and Theorem 19.16 concludes that the Fiat–Shamir scheme is secure. This lemma has no efficiency
claim for `reduction` and fixes one instance; the generic asymptotic theorem is open (#5293). For
Schnorr signatures it is `PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme`. -/
theorem succProbability_eufCmaGame_le [Nonempty T] [Nonempty Z] [DecidableEq C]
    {P : SigmaProtocol X Y T C Z} {keyGen : PMF (X × Y)} {R : X → Y → Prop}
    [∀ x y, Decidable (R x y)] {extract : Y → T → C → Z → C → Z → X}
    {simulate : Y → C → PMF (T × Z)} {δ : ℝ≥0}
    (hkey : ∀ key ∈ keyGen.support, R key.1 key.2) (hsound : P.SpecialSoundOn keyGen R extract)
    (hzk : P.SpecialHVZK R simulate)
    (hcommit : ∀ key ∈ keyGen.support, ∀ t, (P.commit key.1 key.2).map Prod.fst t ≤ δ)
    (fallback : X) (A : Forger Y M (T × Z) Query C)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (eufCmaGame (fiatShamir hashPoint P keyGen) A) : ℝ) ≤
      Qs * (Qs + Qro) * δ + (Qro + 1) / Fintype.card C +
        √((Qro + 1) * Game.succProbability
          (oneWayGame keyGen R (reduction hashPoint P simulate extract fallback A Qs Qro))) := by
  simpa only [NNReal.coe_zero, mul_zero, add_zero] using
    succProbability_eufCmaGame_le_of_closeTo hashPoint hkey hsound hzk
      (fun _ _ => CloseTo.refl _) hcommit fallback A hA

end

end Cslib.Crypto.Protocols.SigmaProtocol
