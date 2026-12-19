/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.Model

import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.RandomPermutation.TargetHit
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop.UntilBad
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Merkle's Puzzles in the Random-Oracle Key-Agreement Model

This module formalizes the random-oracle-model tag/key birthday-collision variant of Merkle's
Puzzles (`merklePuzzles`) — distinct from Merkle 1978's original symmetric-cipher puzzle
construction — as an explicit two-turn `ROMKeyAgreement` protocol over query space `Fin N × Bool`
(where `(i, false)` is puzzle `i`'s public tag and `(i, true)` is puzzle `i`'s secret key), with
`q` distinct puzzle queries for Alice (`2 * q` total queries) and `q` candidate puzzle draws for
Bob (`q + 1` total queries).

All bounds below are **unregistered milestones** toward `#13735` (no `CslibFrontierResults`
registry entry): citations use bibliographic metadata only and serve the quadratic query-gap
optimality follow-up for random-oracle key exchange.

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.MerkleMsg`: public transcript messages (`aliceTags`
  broadcasting Alice's `q` puzzle tags and `bobReply` reporting Bob's first matched tag).
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles`: explicit `ROMKeyAgreement` instance over
  `Fin N × Bool → Digest` (`rounds = 2`, `speaker = ![false, true]`, `[NeZero q]`, `q ≤ N`).
* `Cslib.Crypto.KeyExchange.RandomOracle.merkleRealGame`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merkleIdealGame`: transcript-aware real-or-random
  eavesdropper games passing `(T, kChallenge)` and random-oracle access to `eve`.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_agreement_ge`: unregistered milestone toward
  `#13735` proving the honest key-agreement lower bound
  `1 - (1 - q / N) ^ q - 2 * q ^ 2 / |Digest| ≤ P.agreementProb`.
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_agreement_ge_half`: whenever `N ≤ q ^ 2`
  and `16 * q ^ 2 ≤ |Digest|`, `1 / 2 ≤ P.agreementProb`.
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_eav_ror_le`: unregistered milestone toward
  `#13735` proving that any adaptive `t`-query eavesdropper distinguishes the real session key from
  an independent uniform key with advantage at most `t / N`. Note that
  `Cslib.Crypto.KeyDerivation.roAdvantage_le_mul_guessAdvantage` expects `H`-independent side
  information `info : S → X`, whereas public puzzle tags `H (i, false)` correlate with `H` so Bob
  can detect matches in `q` queries; we therefore prove `≤ t / N` directly via
  `ProbOracleComp.identicalUntilBad_withBadFlag` and `Cslib.RandomPermutation.perm_hit_le`.
* `Cslib.Crypto.KeyExchange.RandomOracle.merkleRealGame_eq_of_keyOnly`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merkleIdealGame_eq_of_keyOnly`: exact evaluation forms for
  transcript- and tag-ignoring eavesdroppers (with `merklePuzzles_totalBudget` summarizing total
  honest query cost `3 * q + 1`).

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [R. C. Merkle, *Secure communications over insecure channels*][Merkle1978], Communications of
  the ACM, 21(4):294–299, 1978, doi:10.1145/359460.359473.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Protocol Messages, Construction, and `ROMKeyAgreement` Interface -/

/-- Public messages sent in Merkle's Puzzles: Alice broadcasts `q` puzzle tags (`aliceTags`) and
Bob replies with the first matched tag (`bobReply`). -/
inductive MerkleMsg (q : ℕ) (Digest : Type) where
  /-- Alice's `q` public puzzle tags. -/
  | aliceTags (tags : Fin q → Digest)
  /-- Bob's optional matched puzzle tag. -/
  | bobReply (matched : Option Digest)
  deriving DecidableEq, Fintype

/-- Alice's round-0 program: sample `q` distinct puzzle indices `a : Fin q ↪ Fin N`, query their
tags `(a r, false)` and keys `(a r, true)`, and send `aliceTags`. -/
private noncomputable def merkleAliceRound0 (N q : ℕ) (hle : q ≤ N) (Digest : Type) :
    ProbOracleComp (ROSpec (Fin N × Bool) Digest)
      (MerkleMsg q Digest × Option (Fin q → Digest × Digest)) := do
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let a ← ProbOracleComp.sample (ProbComp.uniform (Fin q ↪ Fin N))
  let tags ← OracleComp.pi fun r => ProbOracleComp.query (a r, false)
  let keys ← OracleComp.pi fun r => ProbOracleComp.query (a r, true)
  return (.aliceTags tags, some fun r => (tags r, keys r))

private theorem merkleAliceRound0_bounded (N q : ℕ) (hle : q ≤ N) (Digest : Type) :
    (merkleAliceRound0 N q hle Digest).IsQueryBounded (2 * q) := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  unfold merkleAliceRound0
  rw [show 2 * q = 0 + (q + (q + 0)) by omega]
  exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
    (ProbOracleComp.isQueryBounded_pi_query _).bind fun tags =>
      (ProbOracleComp.isQueryBounded_pi_query _).bind fun keys =>
        OracleComp.IsCostBounded.pure (MerkleMsg.aliceTags tags, some fun r => (tags r, keys r)) 0

/-- Find Bob's first draw `j : Fin q` whose tag matches some entry of `tags`. -/
private def findTagMatch {q : ℕ} {Digest : Type} [DecidableEq Digest]
    (tags bTags : Fin q → Digest) : Option (Fin q) :=
  (List.finRange q).find? fun j => decide (∃ r : Fin q, bTags j = tags r)

/-- Bob's round-1 program: sample `q` independent uniform puzzle indices `b : Fin q → Fin N`, query
their tags, look up the first tag match against `aliceTags`, and query the matched secret key. -/
private noncomputable def merkleBobRound1 (N q : ℕ) [NeZero N] (Digest : Type)
    [DecidableEq Digest] :
    List (MerkleMsg q Digest) → ProbOracleComp (ROSpec (Fin N × Bool) Digest)
      (MerkleMsg q Digest × Option Digest)
  | [.aliceTags tags] => do
    let b ← ProbOracleComp.sample (ProbComp.uniform (Fin q → Fin N))
    let bTags ← OracleComp.pi fun j => ProbOracleComp.query (b j, false)
    match findTagMatch tags bTags with
    | some j => do
      let k ← ProbOracleComp.query (b j, true)
      return (.bobReply (some (bTags j)), some k)
    | none => return (.bobReply none, none)
  | _ => pure (.bobReply none, none)

private theorem merkleBobRound1_bounded (N q : ℕ) [NeZero N] (Digest : Type) [DecidableEq Digest]
    (pref : List (MerkleMsg q Digest)) :
    (merkleBobRound1 N q Digest pref).IsQueryBounded (q + 1) := by
  cases pref with
  | nil => exact OracleComp.IsCostBounded.pure _ _
  | cons m rest =>
    cases m with
    | bobReply _ => exact OracleComp.IsCostBounded.pure _ _
    | aliceTags tags =>
      cases rest with
      | cons _ _ => exact OracleComp.IsCostBounded.pure _ _
      | nil =>
        unfold merkleBobRound1
        rw [show q + 1 = 0 + (q + 1) from (Nat.zero_add _).symm]
        refine (ProbOracleComp.IsQueryBounded.sample _).bind fun b => ?_
        refine (ProbOracleComp.isQueryBounded_pi_query _).bind fun bTags => ?_
        cases findTagMatch tags bTags with
        | none => exact OracleComp.IsCostBounded.pure _ _
        | some j =>
          rw [show (1 : ℕ) = 1 + 0 from rfl]
          exact (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin N × Bool) Digest)
            (b j, true)).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Two-turn random-oracle key-agreement protocol (`ROMKeyAgreement`) for Merkle's Puzzles over `N`
puzzles with `q` queries for Alice (`2 * q` total queries) and `q` candidate puzzle draws for Bob
(`q + 1` total queries). When `bobReply` is `none`, Alice derives her first puzzle key
`H (a 0, true)` so the real key stays unrevealed even on honest misses. -/
noncomputable def merklePuzzles (N q : ℕ) [NeZero q] (hle : q ≤ N)
    (Digest : Type) [DecidableEq Digest] [Nonempty Digest] :
    ROMKeyAgreement (Fin N × Bool) Digest (MerkleMsg q Digest) Digest where
  rounds := 2
  speaker := ![false, true]
  StateA := Option (Fin q → Digest × Digest)
  StateB := Option Digest
  initA := none
  initB := none
  aliceStep r sA _ :=
    if r.val = 0 then merkleAliceRound0 N q hle Digest else pure (.bobReply none, sA)
  bobStep r sB pref :=
    let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
    if r.val = 1 then merkleBobRound1 N q Digest pref else pure (.bobReply none, sB)
  aliceKey sA T :=
    match sA, T with
    | some tbl, [_, .bobReply (some tHit)] =>
        match (List.finRange q).find? fun r => decide ((tbl r).1 = tHit) with
        | some r => (tbl r).2
        | none => (tbl 0).2
    | some tbl, _ => (tbl 0).2
    | none, _ => Classical.arbitrary Digest
  bobKey sB _ := sB.getD (Classical.arbitrary Digest)
  stepBound := ![2 * q, q + 1]
  aliceStep_bounded r _ _ hsp := by
    fin_cases r
    · exact merkleAliceRound0_bounded N q hle Digest
    · exact absurd hsp (by decide)
  bobStep_bounded r _ pref hsp := by
    let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
    fin_cases r
    · exact absurd hsp (by decide)
    · exact merkleBobRound1_bounded N q Digest pref

/-- `merklePuzzles` has `2` interactive turns. -/
@[simp] theorem merklePuzzles_rounds (N q : ℕ) [NeZero q] (hle : q ≤ N)
    (Digest : Type) [DecidableEq Digest] [Nonempty Digest] :
    (merklePuzzles N q hle Digest).rounds = 2 := by
  rfl

/-- Alice speaks on turn `0` of `merklePuzzles`. -/
@[simp] theorem merklePuzzles_speaker_zero (N q : ℕ) [NeZero q] (hle : q ≤ N)
    (Digest : Type) [DecidableEq Digest] [Nonempty Digest] :
    (merklePuzzles N q hle Digest).speaker ⟨0, by simp⟩ = false := by
  rfl

/-- Bob speaks on turn `1` of `merklePuzzles`. -/
@[simp] theorem merklePuzzles_speaker_one (N q : ℕ) [NeZero q] (hle : q ≤ N)
    (Digest : Type) [DecidableEq Digest] [Nonempty Digest] :
    (merklePuzzles N q hle Digest).speaker ⟨1, by simp⟩ = true := by
  rfl

/-- Alice's turn-0 query budget in `merklePuzzles` is `2 * q`. -/
@[simp] theorem merklePuzzles_stepBound_zero (N q : ℕ) [NeZero q] (hle : q ≤ N)
    (Digest : Type) [DecidableEq Digest] [Nonempty Digest] :
    (merklePuzzles N q hle Digest).stepBound ⟨0, by simp⟩ = 2 * q := by
  rfl

/-- Bob's turn-1 query budget in `merklePuzzles` is `q + 1`. -/
@[simp] theorem merklePuzzles_stepBound_one (N q : ℕ) [NeZero q] (hle : q ≤ N)
    (Digest : Type) [DecidableEq Digest] [Nonempty Digest] :
    (merklePuzzles N q hle Digest).stepBound ⟨1, by simp⟩ = q + 1 := by
  rfl

/-- Alice's total query budget in `merklePuzzles` is `2 * q`. -/
@[simp] theorem merklePuzzles_partyBudget_false (N q : ℕ) [NeZero q] (hle : q ≤ N)
    (Digest : Type) [DecidableEq Digest] [Nonempty Digest] :
    (merklePuzzles N q hle Digest).partyBudget false = 2 * q := by
  simp only [ROMKeyAgreement.partyBudget, ROMKeyAgreement.partyTurnBound, merklePuzzles]
  erw [Fin.sum_univ_two]
  simp

/-- Bob's total query budget in `merklePuzzles` is `q + 1`. -/
@[simp] theorem merklePuzzles_partyBudget_true (N q : ℕ) [NeZero q] (hle : q ≤ N)
    (Digest : Type) [DecidableEq Digest] [Nonempty Digest] :
    (merklePuzzles N q hle Digest).partyBudget true = q + 1 := by
  simp only [ROMKeyAgreement.partyBudget, ROMKeyAgreement.partyTurnBound, merklePuzzles]
  erw [Fin.sum_univ_two]
  simp

/-- Total query budget of `merklePuzzles N q hle Digest` equals `3 * q + 1`. -/
@[simp] theorem merklePuzzles_totalBudget (N q : ℕ) [NeZero q] (hle : q ≤ N)
    (Digest : Type) [DecidableEq Digest] [Nonempty Digest] :
    (merklePuzzles N q hle Digest).totalBudget = 3 * q + 1 := by
  have hsum := ROMKeyAgreement.partyBudget_add (merklePuzzles N q hle Digest)
  rw [merklePuzzles_partyBudget_false, merklePuzzles_partyBudget_true] at hsum
  omega

/-- Alice's state space in `merklePuzzles` is finite. -/
noncomputable instance (N q : ℕ) [NeZero q] (hle : q ≤ N) (Digest : Type) [Fintype Digest]
    [DecidableEq Digest] [Nonempty Digest] : Fintype (merklePuzzles N q hle Digest).StateA :=
  inferInstanceAs (Fintype (Option (Fin q → Digest × Digest)))

/-- Alice's states in `merklePuzzles` have decidable equality. -/
noncomputable instance (N q : ℕ) [NeZero q] (hle : q ≤ N) (Digest : Type) [DecidableEq Digest]
    [Nonempty Digest] : DecidableEq (merklePuzzles N q hle Digest).StateA :=
  inferInstanceAs (DecidableEq (Option (Fin q → Digest × Digest)))

/-- Bob's state space in `merklePuzzles` is finite. -/
noncomputable instance (N q : ℕ) [NeZero q] (hle : q ≤ N) (Digest : Type) [Fintype Digest]
    [DecidableEq Digest] [Nonempty Digest] : Fintype (merklePuzzles N q hle Digest).StateB :=
  inferInstanceAs (Fintype (Option Digest))

/-- Bob's states in `merklePuzzles` have decidable equality. -/
noncomputable instance (N q : ℕ) [NeZero q] (hle : q ≤ N) (Digest : Type) [DecidableEq Digest]
    [Nonempty Digest] : DecidableEq (merklePuzzles N q hle Digest).StateB :=
  inferInstanceAs (DecidableEq (Option Digest))

/-! ### Execution Reduction to Pure `(a, b, hTag, hKey)` Sampling -/

/-- Target puzzle index in `Fin N` selected by `(hTag, a, b)`: the matched puzzle index when
`findTagMatch` succeeds, or Alice's first puzzle `a 0` otherwise. -/
private def targetIdx {N q : ℕ} [NeZero q] {Digest : Type} [DecidableEq Digest]
    (hTag : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N) : Fin N :=
  let tags := fun r => hTag (a r)
  let bTags := fun j => hTag (b j)
  match findTagMatch tags bTags with
  | some j =>
      match (List.finRange q).find? fun r => decide (tags r = bTags j) with
      | some r => a r
      | none => a 0
  | none => a 0

/-- Public transcript produced by `merklePuzzles` on `(hTag, a, b)`. -/
private def merkleTranscript {N q : ℕ} {Digest : Type} [DecidableEq Digest]
    (hTag : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N) :
    List (MerkleMsg q Digest) :=
  let tags := fun r => hTag (a r)
  let bTags := fun j => hTag (b j)
  match findTagMatch tags bTags with
  | some j => [.aliceTags tags, .bobReply (some (bTags j))]
  | none => [.aliceTags tags, .bobReply none]

/-- Bob's derived key on `(hTag, hKey, a, b)`. -/
private noncomputable def merkleBobKey {N q : ℕ} {Digest : Type} [DecidableEq Digest]
    [Nonempty Digest] (hTag hKey : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N) :
    Digest :=
  match findTagMatch (fun r => hTag (a r)) (fun j => hTag (b j)) with
  | some j => hKey (b j)
  | none => Classical.arbitrary Digest

/-- Split `(Fin N × Bool → Digest)` into tag oracle `hTag` and key oracle `hKey`. -/
private def splitOracleEquiv (N : ℕ) (Digest : Type) :
    (Fin N × Bool → Digest) ≃ (Fin N → Digest) × (Fin N → Digest) where
  toFun H := (fun i => H (i, false), fun i => H (i, true))
  invFun p q := if q.2 then p.2 q.1 else p.1 q.1
  left_inv H := funext fun ⟨_, b⟩ => by cases b <;> rfl
  right_inv _ := Prod.ext rfl rfl

private theorem uniform_splitOracle_bind {N : ℕ} {Digest α : Type}
    [Fintype Digest] [Nonempty Digest] (f : (Fin N × Bool → Digest) → PMF α) :
    (PMF.uniformOfFintype (Fin N × Bool → Digest)).bind f =
      (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
        (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
          f ((splitOracleEquiv N Digest).symm (hTag, hKey)) := by
  relabel_uniform (splitOracleEquiv N Digest) with p
  rw [Equiv.symm_apply_apply]

private theorem eval_merkleAliceRound0_map {N q : ℕ} (hle : q ≤ N) (Digest : Type)
    (H : Fin N × Bool → Digest) :
    ProbComp.eval ((merkleAliceRound0 N q hle Digest).run fun x => pure (H x)) =
      let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
      (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
        PMF.pure (.aliceTags (fun r => H (a r, false)),
          some fun r => (H (a r, false), H (a r, true))) := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  simp only [merkleAliceRound0, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_pure, ProbOracleComp.run_pi_query, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.pure_bind]

private theorem eval_merkleBobRound1_map {N q : ℕ} [NeZero N] {Digest : Type}
    [DecidableEq Digest] (H : Fin N × Bool → Digest) (tags : Fin q → Digest) :
    ProbComp.eval ((merkleBobRound1 N q Digest [.aliceTags tags]).run fun x => pure (H x)) =
      (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
        match findTagMatch tags (fun j => H (b j, false)) with
        | some j => PMF.pure (.bobReply (some (H (b j, false))), some (H (b j, true)))
        | none => PMF.pure (.bobReply none, none) := by
  simp only [merkleBobRound1, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_pi_query, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  cases h : findTagMatch tags (fun j => H (b j, false)) <;>
    simp [h, ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_pure]

private theorem execPrefix_merklePuzzles_map {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [DecidableEq Digest] [Nonempty Digest]
    (hTag hKey : Fin N → Digest) :
    let P := merklePuzzles N q hle Digest
    (ROMKeyAgreement.execPrefix P P.rounds le_rfl
        ((splitOracleEquiv N Digest).symm (hTag, hKey))).map
        (fun ⟨T, vA, vB⟩ => (List.ofFn T,
          P.aliceKey vA.lastState (List.ofFn T), P.bobKey vB.lastState (List.ofFn T))) =
      let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
      let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
      (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
        (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
          PMF.pure (merkleTranscript hTag a b, hKey (targetIdx hTag a b),
            merkleBobKey hTag hKey a b) := by
  dsimp only
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
  let H := (splitOracleEquiv N Digest).symm (hTag, hKey)
  have hround0 : (ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 1
        (@Nat.le_succ 1) H).map (fun ⟨T, vA, _⟩ => (T 0, vA.lastState)) =
      ProbComp.eval ((merkleAliceRound0 N q hle Digest).run fun q' => pure (H q')) := by
    erw [ROMKeyAgreement.execPrefix.eq_2 (merklePuzzles N q hle Digest) H,
      ROMKeyAgreement.execPrefix.eq_1 (merklePuzzles N q hle Digest) H, PMF.pure_bind]
    dsimp only [ROMKeyAgreement.partyInit]
    erw [show (merklePuzzles N q hle Digest).speaker ⟨0, Nat.zero_lt_succ 1⟩ = false from rfl]
    simp only [ROMKeyAgreement.partyStep, ROMKeyAgreement.activeState, List.ofFn_zero]
    rw [PMF.map_comp, ← ProbOracleComp.map_fst_eval_runLog]
    rfl
  have hcast : (ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl H).map
        (fun ⟨T, vA, vB⟩ => (List.ofFn T, (merklePuzzles N q hle Digest).aliceKey vA.lastState
          (List.ofFn T), (merklePuzzles N q hle Digest).bobKey vB.lastState (List.ofFn T))) =
      ((ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 1 (@Nat.le_succ 1) H).map
        (fun ⟨T, vA, _⟩ => (T 0, vA.lastState))).bind fun ⟨m₁, sA⟩ =>
        (ProbComp.eval ((merkleBobRound1 N q Digest [m₁]).run fun q' => pure (H q'))).map
          fun ⟨m₂, sB'⟩ => ([m₁, m₂], (merklePuzzles N q hle Digest).aliceKey sA [m₁, m₂],
            (merklePuzzles N q hle Digest).bobKey sB' [m₁, m₂]) := by
    erw [ROMKeyAgreement.execPrefix.eq_2 (merklePuzzles N q hle Digest) H, PMF.map_bind,
      PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨T₁, vA₁, _⟩ _ => ?_
    dsimp only
    erw [show (merklePuzzles N q hle Digest).speaker ⟨1, Nat.lt_succ_self 1⟩ = true from rfl]
    simp only [ROMKeyAgreement.partyStep, ROMKeyAgreement.activeState, List.ofFn_succ,
      List.ofFn_zero, ← ProbOracleComp.map_fst_eval_runLog, PMF.map_comp, Function.comp_def,
      ROMKeyAgreement.PartyRun.lastState]
    rfl
  erw [hcast, hround0, eval_merkleAliceRound0_map]
  dsimp only [merklePuzzles]
  simp only [PMF.bind_bind, PMF.pure_bind, eval_merkleBobRound1_map, PMF.map_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  cases hf : findTagMatch (fun r => hTag (a r)) (fun j => hTag (b j)) with
  | none => simp [H, splitOracleEquiv, hf, merkleTranscript, targetIdx, merkleBobKey]
  | some j =>
    simp only [H, splitOracleEquiv, Equiv.coe_fn_symm_mk, Bool.false_eq_true, ite_false, ite_true,
      hf, PMF.pure_map, merkleTranscript, targetIdx, merkleBobKey, Option.getD_some]
    cases (List.finRange q).find? fun r => decide (hTag (a r) = hTag (b j)) <;> rfl

/-- Joint execution law for `merklePuzzles` against a uniform random oracle: shared across
agreement and real-or-random security proofs. -/
private theorem merklePuzzles_bind_exec {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest β : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (f : (Fin N × Bool → Digest) → List (MerkleMsg q Digest) → Digest → Digest → PMF β) :
    let P := merklePuzzles N q hle Digest
    (PMF.uniformOfFintype (Fin N × Bool → Digest)).bind (fun H =>
      (ROMKeyAgreement.execPrefix P P.rounds le_rfl H).bind fun ⟨T, vA, vB⟩ =>
        f H (List.ofFn T) (P.aliceKey vA.lastState (List.ofFn T))
          (P.bobKey vB.lastState (List.ofFn T))) =
      let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
      let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
      (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
        (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
          (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
            (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
              f ((splitOracleEquiv N Digest).symm (hTag, hKey)) (merkleTranscript hTag a b)
                (hKey (targetIdx hTag a b)) (merkleBobKey hTag hKey a b) := by
  dsimp only
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
  rw [uniform_splitOracle_bind]
  let P := merklePuzzles N q hle Digest
  let mkH (hTag hKey : Fin N → Digest) := (splitOracleEquiv N Digest).symm (hTag, hKey)
  conv_lhs =>
    arg 2
    ext hTag
    arg 2
    ext hKey
    erw [show ((ROMKeyAgreement.execPrefix P P.rounds le_rfl (mkH hTag hKey)).bind
          fun ⟨T, vA, vB⟩ => f (mkH hTag hKey) (List.ofFn T)
            (P.aliceKey vA.lastState (List.ofFn T)) (P.bobKey vB.lastState (List.ofFn T))) =
        ((ROMKeyAgreement.execPrefix P P.rounds le_rfl (mkH hTag hKey)).map fun ⟨T, vA, vB⟩ =>
          (List.ofFn T, P.aliceKey vA.lastState (List.ofFn T),
            P.bobKey vB.lastState (List.ofFn T))).bind fun ⟨T', kA, kB⟩ =>
          f (mkH hTag hKey) T' kA kB from by
            rw [PMF.bind_map]
            rfl]
    erw [execPrefix_merklePuzzles_map hle hTag hKey]
    simp only [PMF.bind_bind, PMF.pure_bind]
  pmf_swap

/-! ### Honest Agreement Bound (`toOuterMeasure_iid_forall` + Tag Collision Union Bound) -/

private theorem merkle_agree_of_hit_and_noColl {N q : ℕ} [NeZero q] {Digest : Type}
    [DecidableEq Digest] [Nonempty Digest]
    (hTag hKey : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N)
    (hhit : ∃ j : Fin q, b j ∈ Set.range a)
    (hcollA : ∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → hTag (a r₁) ≠ hTag (a r₂))
    (hcollAB : ∀ r₁ r₂ : Fin q, a r₁ ≠ b r₂ → hTag (a r₁) ≠ hTag (b r₂)) :
    hKey (targetIdx hTag a b) = merkleBobKey hTag hKey a b := by
  rcases hhit with ⟨j₀, r₀, hr₀⟩
  have hsome : (findTagMatch (fun r => hTag (a r)) (fun j => hTag (b j))).isSome :=
    List.find?_isSome.mpr ⟨j₀, List.mem_finRange j₀, decide_eq_true ⟨r₀, congrArg hTag hr₀.symm⟩⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨j, hj⟩
  rcases by simpa [findTagMatch] using List.find?_some hj with ⟨r, hr⟩
  have hba : b j = a r := by
    by_contra hne
    exact hcollAB r j (Ne.symm hne) hr.symm
  have hfindR : ((List.finRange q).find? fun r' => decide (hTag (a r') = hTag (b j))).isSome :=
    List.find?_isSome.mpr ⟨r, List.mem_finRange r, decide_eq_true hr.symm⟩
  rcases Option.isSome_iff_exists.mp hfindR with ⟨r', hr'⟩
  have heq : hTag (a r') = hTag (b j) := by simpa using List.find?_some hr'
  have hr_eq : r' = r := by
    by_contra hne
    exact hcollA r' r hne (heq.trans hr)
  subst hr_eq
  simp only [targetIdx, merkleBobKey, hj, hr']
  rw [hba]

private theorem noTagColl_fail_le {N q : ℕ} {Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    (a : Fin q ↪ Fin N) (b : Fin q → Fin N) :
    (PMF.uniformOfFintype (Fin N → Digest)).toOuterMeasure
        {hTag | ¬ ((∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → hTag (a r₁) ≠ hTag (a r₂)) ∧
          (∀ r₁ r₂ : Fin q, a r₁ ≠ b r₂ → hTag (a r₁) ≠ hTag (b r₂)))} ≤
      ((2 * q ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) := by
  classical
  let E : Bool × Fin q × Fin q → Set (Fin N → Digest)
    | (false, r₁, r₂) => if r₁ ≠ r₂ then {hTag | hTag (a r₁) = hTag (a r₂)} else ∅
    | (true, r₁, r₂) => if a r₁ ≠ b r₂ then {hTag | hTag (a r₁) = hTag (b r₂)} else ∅
  refine ((MeasureTheory.measure_mono fun hTag hnot => by
      simp only [Set.mem_ofPred_eq, not_and_or, not_forall, not_not] at hnot
      rcases hnot with ⟨r₁, r₂, hne, heq⟩ | ⟨r₁, r₂, hne, heq⟩
      · exact Set.mem_iUnion.mpr ⟨(false, r₁, r₂), by simp [E, hne, heq]⟩
      · exact Set.mem_iUnion.mpr ⟨(true, r₁, r₂), by simp [E, hne, heq]⟩).trans
    (MeasureTheory.measure_iUnion_fintype_le _ E)).trans
    ((Finset.sum_le_sum (g := fun _ => (Fintype.card Digest : ℝ≥0∞)⁻¹)
      fun ⟨k, r₁, r₂⟩ _ => ?_).trans_eq (by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          ENNReal.div_eq_inv_mul, sq]
        ring))
  have hpi (i j : Fin N) (hij : i ≠ j) :
      (PMF.uniformOfFintype (Fin N → Digest)).toOuterMeasure {f | f i = f j} ≤
        (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
    simpa [← Cslib.Probability.PMF.pi_uniformOfFintype] using le_of_eq <|
      Cslib.Probability.PMF.toOuterMeasure_pi_eq_of_uniform
        (fun _ : Fin N => PMF.uniformOfFintype Digest) hij rfl
  rcases k with _ | _ <;> dsimp only [E] <;> split_ifs with h
  · exact hpi _ _ (a.injective.ne h)
  · simp
  · exact hpi _ _ h
  · simp

private theorem bob_miss_prob_eq {N q : ℕ} [NeZero N] (hle : q ≤ N) (a : Fin q ↪ Fin N) :
    (PMF.uniformOfFintype (Fin q → Fin N)).toOuterMeasure
        {b : Fin q → Fin N | ¬ ∃ j : Fin q, b j ∈ Set.range a} =
      ENNReal.ofReal ((1 - (q : ℝ) / (N : ℝ)) ^ q) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hqle : (q : ℝ) ≤ N := by exact_mod_cast hle
  have hhit : (PMF.uniformOfFintype (Fin N)).toOuterMeasure (Set.range a)ᶜ =
      ENNReal.ofReal (1 - (q : ℝ) / (N : ℝ)) := by
    rw [PMF.toOuterMeasure_uniformOfFintype,
      show (Finset.univ.filter fun x : Fin N => x ∈ (Set.range a)ᶜ) =
        Finset.univ \ Finset.univ.image a from by
          ext x
          simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ a.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, ← div_eq_mul_inv,
      show (1 : ℝ) - (q : ℝ) / N = ((N - q : ℕ) : ℝ) / N from by
        rw [Nat.cast_sub hle]
        field_simp,
      ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [← Cslib.Probability.PMF.iid_uniformOfFintype (α := Fin N) q,
    show {b : Fin q → Fin N | ¬ ∃ j : Fin q, b j ∈ Set.range a} =
      {v : Fin q → Fin N | ∀ j, v j ∈ (Set.range a)ᶜ} from by
        ext
        simp,
    Cslib.Probability.PMF.toOuterMeasure_iid_forall, hhit,
    ← ENNReal.ofReal_pow (by linarith [(div_le_one hNpos).mpr hqle])]

private theorem merkle_disagree_prob_le {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] :
    let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
    (((PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
      (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
        (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
          (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
            PMF.pure (decide (hKey (targetIdx hTag a b) ≠ merkleBobKey hTag hKey a b))) true) ≤
      ENNReal.ofReal ((1 - (q : ℝ) / (N : ℝ)) ^ q) +
        ((2 * q ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) := by
  dsimp only
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _
    {b | ∃ j : Fin q, b j ∈ Set.range a} {true} _ fun b _ hb => ?_).trans
      (add_le_add (le_of_eq (bob_miss_prob_eq hle a)) le_rfl)
  simpa only [add_zero] using (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _
    {hTag | (∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → hTag (a r₁) ≠ hTag (a r₂)) ∧
      (∀ r₁ r₂ : Fin q, a r₁ ≠ b r₂ → hTag (a r₁) ≠ hTag (b r₂))}
    {true} 0 fun hTag _ hcoll => by
      simp [merkle_agree_of_hit_and_noColl hTag _ a b hb hcoll.1 hcoll.2, PMF.bind_const]).trans
    (add_le_add (noTagColl_fail_le a b) le_rfl)

/-- Honest agreement lower bound for `merklePuzzles` (unregistered milestone toward `#13735`):
`(merklePuzzles N q hle Digest).agreementProb ≥ 1 - (1 - q / N) ^ q - 2 * q ^ 2 / |Digest|`. -/
theorem merklePuzzles_agreement_ge {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] :
    1 - (1 - (q : ℝ) / (N : ℝ)) ^ q - (2 * (q : ℝ) ^ 2) / (Fintype.card Digest : ℝ) ≤
      (merklePuzzles N q hle Digest).agreementProb := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
  classical
  let P := merklePuzzles N q hle Digest
  let S : Set ((Fin P.rounds → MerkleMsg q Digest) ×
      ROMKeyAgreement.PartyRun P false P.rounds le_rfl ×
      ROMKeyAgreement.PartyRun P true P.rounds le_rfl) :=
    {x | let (T, vA, vB) := x
      P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T)}
  have hcompl : 1 - P.agreementProb = (P.jointFullLaw.toOuterMeasure Sᶜ).toReal :=
    (eq_sub_of_add_eq' (Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      P.jointFullLaw S)).symm
  have hlaw : P.jointFullLaw.toOuterMeasure Sᶜ =
      (((PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
        (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
          (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
            (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
              PMF.pure
                (decide (hKey (targetIdx hTag a b) ≠ merkleBobKey hTag hKey a b))) true) := by
    rw [← Cslib.Probability.PMF.bind_pure_decide_apply_true]
    simpa [P, S, ROMKeyAgreement.jointFullLaw] using congrArg (· true)
      (merklePuzzles_bind_exec hle fun _ _ (kA kB : Digest) => PMF.pure (decide (kA ≠ kB)))
  have hpow_nn : 0 ≤ (1 - (q : ℝ) / (N : ℝ)) ^ q := pow_nonneg (by
    have hqle : (q : ℝ) ≤ N := by exact_mod_cast hle
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    linarith [(div_le_one hNpos).mpr hqle]) q
  have hbound : P.jointFullLaw.toOuterMeasure Sᶜ ≤
      ENNReal.ofReal ((1 - (q : ℝ) / (N : ℝ)) ^ q +
        (2 * (q : ℝ) ^ 2) / (Fintype.card Digest : ℝ)) := by
    rw [hlaw]
    refine (merkle_disagree_prob_le hle (Digest := Digest)).trans_eq ?_
    rw [ENNReal.ofReal_add hpow_nn (by positivity),
      ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num)]
    norm_cast
  have hreal : 1 - P.agreementProb ≤
      (1 - (q : ℝ) / (N : ℝ)) ^ q + (2 * (q : ℝ) ^ 2) / (Fintype.card Digest : ℝ) := by
    rw [hcompl]
    ennreal_to_real using hbound
  linarith

/-- Whenever `N ≤ q ^ 2` and `16 * q ^ 2 ≤ |Digest|`, Merkle's Puzzles achieves honest key
agreement probability at least `1 / 2`. -/
theorem merklePuzzles_agreement_ge_half {N q : ℕ} [NeZero q] (hle : q ≤ N)
    (hsq : N ≤ q ^ 2) {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (hdig : 16 * q ^ 2 ≤ Fintype.card Digest) :
    1 / 2 ≤ (merklePuzzles N q hle Digest).agreementProb := by
  let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hqle : (q : ℝ) ≤ N := by exact_mod_cast hle
  have hbase_nn : 0 ≤ 1 - (q : ℝ) / (N : ℝ) := by linarith [(div_le_one hNpos).mpr hqle]
  have hexp : 1 - (q : ℝ) / (N : ℝ) ≤ Real.exp (-((q : ℝ) / (N : ℝ))) := by
    linarith [Real.add_one_le_exp (-((q : ℝ) / (N : ℝ)))]
  have hpow : (1 - (q : ℝ) / (N : ℝ)) ^ q ≤ Real.exp (-1) := by
    calc (1 - (q : ℝ) / (N : ℝ)) ^ q
        ≤ (Real.exp (-((q : ℝ) / (N : ℝ)))) ^ q := pow_le_pow_left₀ hbase_nn hexp q
      _ = Real.exp ((q : ℝ) * (-((q : ℝ) / (N : ℝ)))) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (-1) := by
          apply Real.exp_le_exp.mpr
          have hsqR : (N : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hsq
          have hdiv : (1 : ℝ) ≤ (q : ℝ) ^ 2 / (N : ℝ) := (one_le_div hNpos).mpr hsqR
          linarith [show (q : ℝ) * (-((q : ℝ) / (N : ℝ))) = -((q : ℝ) ^ 2 / (N : ℝ)) by ring]
  have he8 : Real.exp (-1) < 3 / 8 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have hcoll : (2 * (q : ℝ) ^ 2) / (Fintype.card Digest : ℝ) ≤ 1 / 8 := by
    have hcard_pos : (0 : ℝ) < Fintype.card Digest := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_div_iff₀ hcard_pos (by norm_num)]
    cast_linarith [hdig]
  linarith [merklePuzzles_agreement_ge hle (Digest := Digest)]

/-! ### Transcript-Aware ROR Security (`IdenticalUntilBad` + `RandomPermutation.perm_hit_le`) -/

/-- Real ROR eavesdropper game for `merklePuzzles`: run honest parties against `H`, then run
`eve T kAlice` against the same `H`. -/
@[expose] noncomputable def merkleRealGame (N q : ℕ) [NeZero q] (hle : q ≤ N)
    (Digest : Type) [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool) : PMF Bool :=
  let P := merklePuzzles N q hle Digest
  (PMF.uniformOfFintype (Fin N × Bool → Digest)).bind fun H =>
    (ROMKeyAgreement.execPrefix P P.rounds le_rfl H).bind
      fun ⟨T, vA, _⟩ =>
        ProbComp.eval ((eve (List.ofFn T) (P.aliceKey vA.lastState (List.ofFn T))).run
          fun q' => pure (H q'))

/-- Ideal ROR eavesdropper game for `merklePuzzles`: run honest parties against `H`, draw an
independent uniform key `kRand`, then run `eve T kRand` against `H`. -/
@[expose] noncomputable def merkleIdealGame (N q : ℕ) [NeZero q] (hle : q ≤ N)
    (Digest : Type) [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool) : PMF Bool :=
  let P := merklePuzzles N q hle Digest
  (PMF.uniformOfFintype (Fin N × Bool → Digest)).bind fun H =>
    (ROMKeyAgreement.execPrefix P P.rounds le_rfl H).bind
      fun ⟨T, _, _⟩ =>
        (PMF.uniformOfFintype Digest).bind fun kRand =>
          ProbComp.eval ((eve (List.ofFn T) kRand).run fun q' => pure (H q'))

private noncomputable def keyHitHandler {N : ℕ} {Digest : Type}
    (H : Fin N × Bool → Digest) (iStar : Fin N) :
    (q : Fin N × Bool) → StateT (Unit × Bool) PMF Digest :=
  OracleComp.withBadFlag fun q _ => PMF.pure (H q, ((), decide (q.1 = iStar)))

private theorem keyHitHandler_identicalUntilBad {N : ℕ} {Digest : Type}
    (H : Fin N × Bool → Digest) (iStar : Fin N) (kRand : Digest) :
    ProbOracleComp.IdenticalUntilBad
      (keyHitHandler (Function.update H (iStar, true) kRand) iStar)
      (keyHitHandler H iStar) OracleComp.FlagBad := by
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q _ _ _ => ?_
  by_cases hq : q.1 = iStar
  · simp [hq]
  · have hq' : q ≠ (iStar, true) := fun h => hq (congrArg Prod.fst h)
    simp [hq, Function.update_of_ne hq']

private theorem runWith_keyHitHandler_map_fst {N : ℕ} {Digest α : Type}
    (H : Fin N × Bool → Digest) (iStar : Fin N)
    (prog : ProbOracleComp (ROSpec (Fin N × Bool) Digest) α) :
    (ProbOracleComp.runWith (keyHitHandler H iStar) prog ((), false)).map Prod.fst =
      ProbComp.eval (prog.run fun q => pure (H q)) := by
  simpa only [OracleComp.evalWith_eq_interpret, ProbOracleComp.interpret_pure_eq_eval_run] using
    ProbOracleComp.runWith_map_fst_of_reply (keyHitHandler H iStar)
      (fun q => PMF.pure (H q)) (fun q _ => by simp [keyHitHandler, OracleComp.withBadFlag])
      prog ((), false)

private theorem merkleTranscript_perm {N q : ℕ} {Digest : Type} [DecidableEq Digest]
    (π : Equiv.Perm (Fin N)) (hTag : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N) :
    merkleTranscript (hTag ∘ π) (a.trans π.symm.toEmbedding) (π.symm ∘ b) =
      merkleTranscript hTag a b := by
  simp [merkleTranscript]

private theorem targetIdx_perm {N q : ℕ} [NeZero q] {Digest : Type} [DecidableEq Digest]
    (π : Equiv.Perm (Fin N)) (hTag : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N) :
    targetIdx (hTag ∘ π) (a.trans π.symm.toEmbedding) (π.symm ∘ b) =
      π.symm (targetIdx hTag a b) := by
  simp only [targetIdx, Function.comp_def, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  cases findTagMatch (fun r => hTag (a r)) (fun j => hTag (b j)) with
  | none => rfl
  | some j =>
    dsimp only
    cases (List.finRange q).find? (fun x => decide (hTag (a x) = hTag (b j))) <;> rfl

private theorem merkleRealGame_eq_raw {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool) :
    merkleRealGame N q hle Digest eve =
      let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
      let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
      (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
        (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
          (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
            (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
              ProbComp.eval ((eve (merkleTranscript hTag a b) (hKey (targetIdx hTag a b))).run
                fun q' => pure ((splitOracleEquiv N Digest).symm (hTag, hKey) q')) := by
  simpa only [merkleRealGame] using merklePuzzles_bind_exec hle
    (fun H T kA _ => ProbComp.eval ((eve T kA).run fun q' => pure (H q')))

private theorem merkleIdealGame_eq_raw {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool) :
    merkleIdealGame N q hle Digest eve =
      let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
      let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
      (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
        (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
          (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
            (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
              (PMF.uniformOfFintype Digest).bind fun kRand =>
                ProbComp.eval ((eve (merkleTranscript hTag a b) kRand).run
                  fun q' => pure ((splitOracleEquiv N Digest).symm (hTag, hKey) q')) := by
  simpa only [merkleIdealGame] using merklePuzzles_bind_exec hle
    (fun H T _ _ => (PMF.uniformOfFintype Digest).bind fun kRand =>
      ProbComp.eval ((eve T kRand).run fun q' => pure (H q')))

private def permSampleTriEquiv (N q : ℕ) (Digest : Type) (π : Equiv.Perm (Fin N)) :
    ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest)) ≃
      ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest)) where
  toFun | (a, b, hTag) => (a.trans π.symm.toEmbedding, π.symm ∘ b, hTag ∘ π)
  invFun | (a, b, hTag) => (a.trans π.toEmbedding, π ∘ b, hTag ∘ π.symm)
  left_inv | (_, _, _) => by ext <;> simp [Function.comp_def]
  right_inv | (_, _, _) => by ext <;> simp [Function.comp_def]

private def permSampleEquiv (N q : ℕ) (Digest : Type) (π : Equiv.Perm (Fin N)) :
    ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest) × (Fin N → Digest)) ≃
      ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest) × (Fin N → Digest)) where
  toFun | (a, b, hTag, hKey) => (a.trans π.symm.toEmbedding, π.symm ∘ b, hTag ∘ π, hKey ∘ π)
  invFun | (a, b, hTag, hKey) => (a.trans π.toEmbedding, π ∘ b, hTag ∘ π.symm, hKey ∘ π.symm)
  left_inv | (_, _, _, _) => by ext <;> simp [Function.comp_def]
  right_inv | (_, _, _, _) => by ext <;> simp [Function.comp_def]

private theorem uniform_map_targetIdx {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] :
    let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
    let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
    ((PMF.uniformOfFintype ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest))).map
        fun x => targetIdx x.2.2 x.1 x.2.1) =
      PMF.uniformOfFintype (Fin N) := by
  classical
  dsimp only
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
  change _ = PMF.uniformOfFinset Finset.univ Finset.univ_nonempty
  refine Cslib.Probability.PMF.uniformOfFintype_map_eq_uniformOfFinset_of_equiv
    (fun (x : (Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest)) =>
      targetIdx x.2.2 x.1 x.2.1)
    Finset.univ Finset.univ_nonempty (fun _ => Finset.mem_univ _) fun y₁ _ y₂ _ => ?_
  refine ⟨permSampleTriEquiv N q Digest (Equiv.swap y₁ y₂), fun ⟨a, b, hTag⟩ => ?_⟩
  change targetIdx (hTag ∘ Equiv.swap y₁ y₂)
      (a.trans (Equiv.swap y₁ y₂).symm.toEmbedding) ((Equiv.swap y₁ y₂).symm ∘ b) = y₂ ↔
    targetIdx hTag a b = y₁
  rw [targetIdx_perm, (Equiv.swap y₁ y₂).symm_apply_eq, Equiv.swap_apply_right]

/-- For any eavesdropper `eve` whose output law depends only on the key oracle
`fun i => H (i, true)` and the challenge key `k` (ignoring the public transcript and tag queries
`H (·, false)`), `merkleRealGame` samples a uniform slot `iStar : Fin N` and uniform key oracle
`hKey : Fin N → Digest`, returning `evalKey hKey (hKey iStar)`. -/
theorem merkleRealGame_eq_of_keyOnly {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool)
    (evalKey : (Fin N → Digest) → Digest → PMF Bool)
    (heval : ∀ (H : Fin N × Bool → Digest) T k,
      ProbComp.eval ((eve T k).run fun q' => pure (H q')) =
        evalKey (fun i => H (i, true)) k) :
    let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
    merkleRealGame N q hle Digest eve =
      (PMF.uniformOfFintype (Fin N)).bind fun iStar =>
        (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
          evalKey hKey (hKey iStar) := by
  classical
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
  rw [merkleRealGame_eq_raw]
  have heq (a : Fin q ↪ Fin N) (b : Fin q → Fin N) (hTag hKey : Fin N → Digest) :
      ProbComp.eval ((eve (merkleTranscript hTag a b) (hKey (targetIdx hTag a b))).run
        fun q' => pure ((splitOracleEquiv N Digest).symm (hTag, hKey) q')) =
        evalKey hKey (hKey (targetIdx hTag a b)) := by
    simpa [splitOracleEquiv] using heval ((splitOracleEquiv N Digest).symm (hTag, hKey)) _ _
  simp only [heq]
  rw [show ((PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
      (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
        (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
          (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
            evalKey hKey (hKey (targetIdx hTag a b))) =
      ((PMF.uniformOfFintype ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest))).map
          fun (a, b, hTag) => targetIdx hTag a b).bind
        fun iStar => (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
          evalKey hKey (hKey iStar) by
      rw [PMF.bind_map]
      simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, pmf_norm, Function.comp_def],
    uniform_map_targetIdx hle]

/-- For any eavesdropper `eve` whose output law depends only on the key oracle
`fun i => H (i, true)` and the challenge key `k`, `merkleIdealGame` samples a uniform key oracle
`hKey : Fin N → Digest` and an independent uniform key `kRand : Digest`, returning
`evalKey hKey kRand`. -/
theorem merkleIdealGame_eq_of_keyOnly {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool)
    (evalKey : (Fin N → Digest) → Digest → PMF Bool)
    (heval : ∀ (H : Fin N × Bool → Digest) T k,
      ProbComp.eval ((eve T k).run fun q' => pure (H q')) =
        evalKey (fun i => H (i, true)) k) :
    merkleIdealGame N q hle Digest eve =
      (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
        (PMF.uniformOfFintype Digest).bind fun kRand =>
          evalKey hKey kRand := by
  simp only [merkleIdealGame, heval, PMF.bind_const]
  rw [uniform_splitOracle_bind]
  simp only [splitOracleEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, PMF.bind_const]

private theorem merkle_bad_hit_prob_le {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool)
    (t : ℕ) (ht : ∀ T k, (eve T k).IsQueryBounded t) :
    let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
    ((PMF.uniformOfFintype
        ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest) × (Fin N → Digest))).bind
      fun ⟨a, b, hTag, hKey⟩ => (PMF.uniformOfFintype Digest).bind fun kRand =>
        ProbOracleComp.runWith
          (keyHitHandler ((splitOracleEquiv N Digest).symm (hTag, hKey)) (targetIdx hTag a b))
          (eve (merkleTranscript hTag a b) kRand) ((), false)).toOuterMeasure
        {z | OracleComp.FlagBad z.2} ≤ (t : ℝ≥0∞) / (N : ℝ≥0∞) := by
  dsimp only
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let μAll := PMF.uniformOfFintype
    ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest) × (Fin N → Digest))
  let μP := PMF.uniformOfFintype (Equiv.Perm (Fin N))
  let mkH (hTag hKey : Fin N → Digest) := (splitOracleEquiv N Digest).symm (hTag, hKey)
  let run (π : Equiv.Perm (Fin N)) (a : Fin q ↪ Fin N) (b : Fin q → Fin N)
      (hTag hKey : Fin N → Digest) (kRand : Digest) := ProbOracleComp.runWith (keyHitHandler
    (fun q' => mkH hTag hKey (π q'.1, q'.2)) (π.symm (targetIdx hTag a b)))
    (eve (merkleTranscript hTag a b) kRand) ((), false)
  rw [show (μAll.bind fun ⟨a, b, hTag, hKey⟩ => (PMF.uniformOfFintype Digest).bind fun kRand =>
      ProbOracleComp.runWith (keyHitHandler (mkH hTag hKey) (targetIdx hTag a b))
        (eve (merkleTranscript hTag a b) kRand) ((), false)) =
      μAll.bind fun ⟨a, b, hTag, hKey⟩ => (PMF.uniformOfFintype Digest).bind fun kRand =>
        μP.bind fun π => run π a b hTag hKey kRand from by
    trans μP.bind fun π => μAll.bind fun ⟨a, b, hTag, hKey⟩ =>
        (PMF.uniformOfFintype Digest).bind fun kRand => run π a b hTag hKey kRand
    · drop_uniform ← with π
      dsimp only [run]
      rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (permSampleEquiv N q Digest π)]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, b, hTag, hKey⟩ _ =>
        Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun kRand _ => ?_
      simp only [permSampleEquiv, Equiv.coe_fn_mk, merkleTranscript_perm, targetIdx_perm,
        show mkH (hTag ∘ π) (hKey ∘ π) = fun q' => mkH hTag hKey (π q'.1, q'.2) from
          funext fun ⟨_, c⟩ => by cases c <;> rfl]
    · dsimp only [run]
      pmf_swap]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ⟨a, b, hTag, hKey⟩ =>
    Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun kRand => ?_
  have hperm (π : Equiv.Perm (Fin N)) :
      keyHitHandler (fun q' => mkH hTag hKey (π q'.1, q'.2)) (π.symm (targetIdx hTag a b)) =
        RandomPermutation.permHitOracle (mkH hTag hKey) π (targetIdx hTag a b) := by
    funext q'
    simp [keyHitHandler, RandomPermutation.permHitOracle, Equiv.eq_symm_apply]
  simpa only [μP, run, hperm, Fintype.card_fin] using RandomPermutation.perm_hit_le
    (mkH hTag hKey) (targetIdx hTag a b) (eve (merkleTranscript hTag a b) kRand) t (ht _ _)

/-- Transcript-aware ROR security for `merklePuzzles` (unregistered milestone toward `#13735`):
for any adaptive `t`-query eavesdropper
`eve : List (MerkleMsg q Digest) → Digest → ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool`
receiving the full public transcript `T` (`aliceTags`, `bobReply`) and a challenge key, `eve`
distinguishes `merkleRealGame` from `merkleIdealGame` with advantage at most `t / N`. -/
theorem merklePuzzles_eav_ror_le {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool)
    (t : ℕ) (ht : ∀ T k, (eve T k).IsQueryBounded t) :
    |(merkleRealGame N q hle Digest eve true).toReal -
      (merkleIdealGame N q hle Digest eve true).toReal| ≤
      (t : ℝ) / (N : ℝ) := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
  let μAll := PMF.uniformOfFintype
    ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest) × (Fin N → Digest))
  let mkH (hTag hKey : Fin N → Digest) := (splitOracleEquiv N Digest).symm (hTag, hKey)
  have hreal_upd : merkleRealGame N q hle Digest eve = μAll.bind fun ⟨a, b, hTag, hKey⟩ =>
      (PMF.uniformOfFintype Digest).bind fun kRand => ProbComp.eval
        ((eve (merkleTranscript hTag a b) kRand).run fun q' =>
          pure (Function.update (mkH hTag hKey) (targetIdx hTag a b, true) kRand q')) := by
    rw [merkleRealGame_eq_raw]
    dsimp only
    conv_rhs => simp only [μAll, ← Cslib.Probability.PMF.uniformOfFintype_prod, pmf_norm]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hTag _ => ?_
    rw [Cslib.Probability.PMF.bind_uniformOfFintype_update (targetIdx hTag a b), PMF.bind_comm]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hKey _ =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun kRand _ => ?_
    simp only [Function.update_self]
    refine congrArg (fun fn => ProbComp.eval ((eve (merkleTranscript hTag a b) kRand).run
      fun q' => pure (fn q'))) (funext fun ⟨i, c⟩ => ?_)
    cases c <;> by_cases hi : i = targetIdx hTag a b <;> simp [mkH, splitOracleEquiv, hi]
  have hideal_prod : merkleIdealGame N q hle Digest eve = μAll.bind fun ⟨a, b, hTag, hKey⟩ =>
      (PMF.uniformOfFintype Digest).bind fun kRand => ProbComp.eval
        ((eve (merkleTranscript hTag a b) kRand).run fun q' => pure (mkH hTag hKey q')) := by
    rw [merkleIdealGame_eq_raw]
    dsimp only
    conv_rhs => simp only [μAll, ← Cslib.Probability.PMF.uniformOfFintype_prod, pmf_norm]
  simp only [← PMF.toOuterMeasure_apply_singleton]
  refine CloseTo.abs_toReal_sub_le (by positivity) (CloseTo.mono ?_
    ((merkle_bad_hit_prob_le hle eve t ht).trans_eq
      (by simp [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (NeZero.pos N))]))) {true}
  rw [hreal_upd, hideal_prod, PMF.toOuterMeasure_bind_apply]
  refine CloseTo.bind_right_tsum μAll fun ⟨a, b, hTag, hKey⟩ _ => ?_
  dsimp only
  rw [PMF.toOuterMeasure_bind_apply]
  refine CloseTo.bind_right_tsum _ fun kRand _ => ?_
  have hub := keyHitHandler_identicalUntilBad (mkH hTag hKey) (targetIdx hTag a b) kRand
  rw [← runWith_keyHitHandler_map_fst, ← runWith_keyHitHandler_map_fst]
  until_bad using hub

/-! ### Concrete Non-Vacuity and Positive-Advantage Witnesses -/

private def eveQueryKeyZero (q : ℕ) (_ : List (MerkleMsg q Bool)) (k : Bool) :
    ProbOracleComp (ROSpec (Fin 2 × Bool) Bool) Bool := do
  let d ← ProbOracleComp.query ((0 : Fin 2), true)
  return decide (d = k)

private example :
    1 / 2 ≤ (merklePuzzles 16 4 (by omega) (Fin 256)).agreementProb :=
  merklePuzzles_agreement_ge_half (N := 16) (q := 4) (hle := by omega) (Digest := Fin 256)
    (by omega) (by norm_num [Fintype.card_fin])

private example :
    (∀ T k, (eveQueryKeyZero 1 T k).IsQueryBounded 1) ∧
      |(merkleRealGame 2 1 (by omega) Bool (eveQueryKeyZero 1) true).toReal -
        (merkleIdealGame 2 1 (by omega) Bool (eveQueryKeyZero 1) true).toReal| = 1 / 4 := by
  refine ⟨fun _ k => (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 2 × Bool) Bool)
    ((0 : Fin 2), true)).bind fun d => OracleComp.IsCostBounded.pure (decide (d = k)) 0, ?_⟩
  let _ : Nonempty (Fin 1 ↪ Fin 2) := ⟨Fin.castLEEmb (by omega)⟩
  let e : (Fin 1 ↪ Fin 2) ≃ Fin 2 :=
    { toFun := (· 0)
      invFun := fun x => ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
      left_inv := fun a => Function.Embedding.ext fun i => by
        rw [Fin.eq_zero i]
        rfl
      right_inv := fun _ => rfl }
  have htarget (hTag : Fin 2 → Bool) (a : Fin 1 ↪ Fin 2) (b : Fin 1 → Fin 2) :
      targetIdx (N := 2) (q := 1) hTag a b = a 0 := by
    simp only [targetIdx]
    split
    · split <;> simp [Fin.eq_zero]
    · rfl
  have h0 (hTag hKey : Fin 2 → Bool) :
      (splitOracleEquiv 2 Bool).symm (hTag, hKey) (0, true) = hKey 0 := rfl
  have hkey1 : ((PMF.uniformOfFintype (Fin 2 → Bool)).bind fun hKey =>
      PMF.pure (decide (hKey 0 = hKey 1))) true = (2 : ℝ≥0∞)⁻¹ := by
    rw [Cslib.Probability.PMF.bind_pure_decide_apply_true,
      ← Cslib.Probability.PMF.pi_uniformOfFintype]
    simpa using Cslib.Probability.PMF.toOuterMeasure_pi_eq_of_uniform
      (fun _ : Fin 2 => PMF.uniformOfFintype Bool) (by decide : (0 : Fin 2) ≠ 1) rfl
  have hreal : (merkleRealGame 2 1 (by omega) Bool (eveQueryKeyZero 1) true).toReal = 3 / 4 := by
    rw [merkleRealGame_eq_raw]
    simp only [eveQueryKeyZero, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, htarget, h0,
      PMF.bind_const]
    rw [show (fun a : Fin 1 ↪ Fin 2 => (PMF.uniformOfFintype (Fin 2 → Bool)).bind fun hKey =>
        PMF.pure (decide (hKey 0 = hKey (a 0)))) = (fun x => (PMF.uniformOfFintype
          (Fin 2 → Bool)).bind fun hKey => PMF.pure (decide (hKey 0 = hKey x))) ∘ e from rfl,
      ← PMF.bind_map, Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_apply,
      tsum_fintype, Fin.sum_univ_two]
    simp only [hkey1, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
    ennreal_to_real
    norm_num
  have hideal : ((PMF.uniformOfFintype (Fin 2 → Bool)).bind fun hKey =>
      (PMF.uniformOfFintype Bool).bind fun kRand => PMF.pure (decide (hKey 0 = kRand))) true =
      (2 : ℝ≥0∞)⁻¹ :=
    Cslib.Probability.PMF.bind_apply_of_forall _ fun _ => by simp
  rw [hreal, merkleIdealGame_eq_raw]
  simp only [eveQueryKeyZero, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, h0,
    PMF.bind_const, hideal]
  ennreal_to_real
  norm_num

end Cslib.Crypto.KeyExchange.RandomOracle
