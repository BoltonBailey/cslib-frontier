/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Init
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Tactic.SuppCases

/-!
# Honest-Committer Games `G₀` and `G₁` for the Random-Oracle Commitment

The proof that `roCommitProtocol` emulates `fcom` with the simulator `roCommitSim` when the
committer is honest (`0 ∉ C`) is a chain of games. This module defines the first two games, as
one step function `honestStep` with a Boolean parameter, and proves the first two links.

1. `G₀` (`honestStep true`) is the real execution, except that the oracle entry `((b, r), h)` of
   the honest committer waits in a side slot (`HonestStatus.pending`) until the opening is
   revealed, by `readOpen` or by `deliverOpen` to an honest receiver. An oracle query at `(b, r)`
   is answered with `h` all the same. `real_to_g0` shows that the real execution has the output
   distribution of `G₀`; its proof goes through an intermediate game in which the oracle is
   `RandomOracle.answer`, with a cache function instead of an association list.
2. `G₁` (`honestStep false`) samples the digest `h` afresh even if `(b, r)` is in the cache
   already, and answers an oracle query at the pair `(b, r)` in the side slot like a query at
   any other point: on a cache miss it draws a fresh sample instead of `h` and caches it, so
   that a repeated query gets the same answer. `g1_g0_identicalUntilBad` shows that `G₁` and
   `G₀` are identical until `badG`, the event that `(b, r)` is in the cache before the opening
   is revealed.

`HonestIdealGame.lean` continues the chain with the game `G₂`; `HonestCommitter.lean` bounds the
probability of `badG` and states the result. The declarations of this module serve that proof
only and are in the namespace `Cslib.Crypto.Protocols.UC.ROCommitmentInternal`. All statements
here are about this library's call-bounded execution model; see the scope and model notes of
`ROCommitment.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.HonestStatus`,
  `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.HonestState`: the state of `G₀` and `G₁`.
* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.honestStep`: the step function of both games,
  with its random-oracle handler `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.honestROEval`.
* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.badG`: the bad event, a predicate on states.

## Main results

* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.real_to_g0`: the real execution has the output
  distribution of `G₀`.
* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.g1_g0_identicalUntilBad`: `G₁` and `G₀` are
  identical until `badG`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ROCommitmentInternal

open Polynomial Probability
open scoped ENNReal NNReal

/-! ### Hop 1: Function-table random oracle `RealFn` -/

/-- State of the function-table real game `RealFn`: the states of the two parties, and the
random oracle as a cache function of `RandomOracle.answer`. -/
private abbrev RealFnState : Type :=
  (CommitterState ℕ ROCommitQuery × ROReceiverState) × (ROCommitQuery → Option ℕ)

/-- One-step transition of the function-table real game `RealFn`. Its random oracle is
`RandomOracle.answer` with the digest distribution `dyadicSample outBits κ`. -/
private noncomputable def realFnStep (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : RealFnState) : PMF (ROExecSpec q × RealFnState) :=
  let (party, roFn) := s
  let (sC, sR) := party
  match q with
  | .inl (i, x) =>
    if i = 0 then
      match x, sC with
      | .commit b, .idle =>
        (dyadicSample saltBits κ).eval.bind fun r =>
          (RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) (b, r) roFn).map
            fun (h, roFn') => (none, ((.committed h (b, r), sR), roFn'))
      | .openCom, .committed h o =>
        PMF.pure (none, ((.opened h o, sR), roFn))
      | _, _ => PMF.pure (none, s)
    else
      if (1 : Fin 2) ∈ C then PMF.pure (none, s)
      else match x, sR with
        | .query, .committed _ => PMF.pure (some .receipt, s)
        | .query, .opened b => PMF.pure (some (.opened b), s)
        | _, _ => PMF.pure (none, s)
  | .inr (.inl _) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .readCommit)) =>
    match sC with
    | .idle => PMF.pure (.inr (.inl (.commitMsg none)), s)
    | .committed h _ | .opened h _ => PMF.pure (.inr (.inl (.commitMsg (some h))), s)
  | .inr (.inr (.inl .readOpen)) =>
    match sC with
    | .opened _ o => PMF.pure (.inr (.inl (.openMsg (some o))), s)
    | _ => PMF.pure (.inr (.inl (.openMsg none)), s)
  | .inr (.inr (.inl (.deliverCommit c))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match sR with
      | .waiting =>
        match sC with
        | .committed h _ | .opened h _ =>
          PMF.pure (.inr (.inl .ack),
            ((sC, if c = h then .committed c else .waiting), roFn))
        | .idle => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (.deliverOpen o))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match sR with
      | .committed h =>
        match sC with
        | .opened _ o' =>
          if o = o' then
            (RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) o roFn).map
              fun (v, roFn') =>
                (.inr (.inl .ack), ((sC, if v = h then .opened o.1 else .committed h), roFn'))
          else PMF.pure (.inr (.inl .ack), s)
        | _ => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, q)))) =>
    if i ∈ C then
      (RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) q roFn).map fun (v, roFn') =>
        (.inr (.inr (.inl (some v))), (party, roFn'))
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr q))) =>
    (RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) q roFn).map fun (v, roFn') =>
      (.inr (.inr (.inr v)), (party, roFn'))

/-- A memoized oracle call whose list cache is read through `RandomOracle.ofList` is a call of
`RandomOracle.answer` on the cache function, also under further maps of the outcome. -/
private theorem memoize_map_map_ofList {α β : Type} (d : ROCommitQuery → PMF ℕ)
    (o : ROCommitQuery) (cache : List (ROCommitQuery × ℕ))
    (f : ℕ × List (ROCommitQuery × ℕ) → α) (g : α → β)
    (k : ℕ × (ROCommitQuery → Option ℕ) → β)
    (h : ∀ v c, g (f (v, c)) = k (v, RandomOracle.ofList c)) :
    ((memoize d o cache).map f).map g =
      (RandomOracle.answer d o (RandomOracle.ofList cache)).map k := by
  rw [← RandomOracle.memoize_map_ofList]
  simp only [PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun ⟨v, c⟩ => h v c)

/-- Replacing the random-oracle association list by its lookup function preserves the environment's
output distribution in the real execution when the committer is honest (`0 ∉ C`). -/
private theorem real_to_realFn (saltBits outBits : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C Z κ z).eval =
      (ProbOracleComp.runWith (realFnStep saltBits outBits κ C) (Z κ z)
        ((.idle, .waiting), fun _ => none)).map Prod.fst := by
  rw [exec_dummyAdversary,
    SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_real_init saltBits outBits κ C)]
  refine ProbOracleComp.runWith_map_fst_of_invariant _ (realFnStep saltBits outBits κ C)
    (fun st : (CommitterState ℕ ROCommitQuery × ROReceiverState) ×
      RandomOracleState ROCommitQuery ℕ => (st.1, RandomOracle.ofList st.2.cache))
    (fun st => st.2.secParam = κ) ?_ ?_ (Z κ z)
    ((.idle, .waiting), { secParam := κ, cache := [] }) rfl
  · intro q ⟨⟨sC, sR⟩, ro⟩ hsec a st' hm
    exact (roCommitProtocol_preserves_secParam saltBits outBits κ C q sC sR ro a st' hm).trans hsec
  intro q ⟨⟨sC, sR⟩, ⟨secP, cache⟩⟩ hsec
  obtain rfl : κ = secP := hsec.symm
  let ro : RandomOracleState ROCommitQuery ℕ := { secParam := κ, cache := cache }
  have hpureInl : ∀ {i} (hi : i ∉ C) {x st st' a},
      ((roCommitHybrid saltBits κ C).handle (.inl (i, x))).run st = pure (a, st') →
      (Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inl (i, x))).run (st, ro))).map
          (fun (a, st') => (a, (st'.1, RandomOracle.ofList st'.2.cache))) =
        PMF.pure (a, (st', RandomOracle.ofList cache)) :=
    fun {_} hi {_ _ _ _} h => (congrArg (PMF.map _)
      (closeEval_real_inl_pure saltBits outBits κ C hi _ _ _ ro _ h)).trans (PMF.pure_map _ _)
  have hpureNet : ∀ {q st st' r},
      ((roCommitHybrid saltBits κ C).handle (.inr q)).run st = pure (r, st') →
      (Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inr (.inl q)))).run (st, ro))).map
          (fun (a, st') => (a, (st'.1, RandomOracle.ofList st'.2.cache))) =
        PMF.pure (.inr (.inl r), (st', RandomOracle.ofList cache)) :=
    fun {_ _ _ _} h => (congrArg (PMF.map _)
      (closeEval_real_plainNet_pure saltBits outBits κ C _ _ _ ro _ h)).trans (PMF.pure_map _ _)
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x <;> cases sC <;> simp only [realFnStep, ↓reduceIte]
      · refine (congrArg (PMF.map _) (closeEval_real_inl_commit saltBits outBits κ C h0 _ sR
          ro rfl)).trans ((PMF.map_bind _ _ _).trans ?_)
        exact congrArg (PMF.bind _)
          (funext fun r => memoize_map_map_ofList _ _ _ _ _ _ fun _ _ => rfl)
      all_goals exact hpureInl h0 (by simp [roCommitHybrid, h0, StateT.run])
    · by_cases h1c : (1 : Fin 2) ∈ C
      · uc_norm [corruptRouter_handle_inl_of_mem _ _ h1c, h1c, ↓reduceIte, realFnStep, one_ne_zero]
      · cases x <;> cases sR <;> simp only [h1c, ↓reduceIte, realFnStep, one_ne_zero] <;>
          exact hpureInl h1c (by simp [roCommitHybrid, h1c, StateT.run])
  · uc_norm [realFnStep]
  · cases q with
    | readCommit | readOpen =>
      cases sC <;> simp only [realFnStep] <;> exact hpureNet (by simp [roCommitHybrid, StateT.run])
    | deliverCommit c =>
      by_cases h1c : (1 : Fin 2) ∈ C <;> [skip; (cases sR <;> [cases sC; skip; skip])] <;>
        simp only [realFnStep, h1c, ↓reduceIte] <;>
        exact hpureNet (by simp [roCommitHybrid, h1c, h0, StateT.run])
    | deliverOpen o =>
      by_cases h1c : (1 : Fin 2) ∈ C <;> [skip; (cases sR <;> [skip; cases sC; skip])] <;>
        simp only [realFnStep, h1c, ↓reduceIte]
      case neg.committed.opened h h' o' =>
        by_cases hoo : o = o'
        · subst hoo
          refine (congrArg (PMF.map _) (closeEval_real_deliverOpen_query saltBits outBits κ C h1c
            (.opened h' o) h o ro rfl (Or.inr ⟨h', rfl⟩))).trans ?_
          simp only [↓reduceIte]
          exact memoize_map_map_ofList _ _ _ _ _ _ fun _ _ => rfl
        · simp only [hoo, ↓reduceIte]
          exact hpureNet (by simp [roCommitHybrid, h1c, h0, hoo, StateT.run])
      all_goals exact hpureNet (by simp [roCommitHybrid, h1c, h0, StateT.run])
  · by_cases hi : i ∈ C
    · refine (congrArg (PMF.map _)
        (closeEval_real_roParty saltBits outBits κ C i q _ _)).trans ?_
      simp only [hi, ↓reduceIte, realFnStep]
      exact memoize_map_map_ofList _ _ _ _ _ _ fun _ _ => rfl
    · uc_norm [hi, ↓reduceIte, realFnStep]
  · refine (congrArg (PMF.map _)
      (closeEval_real_roBackdoor saltBits outBits κ C q _ _)).trans ?_
    simp only [realFnStep]
    exact memoize_map_map_ofList _ _ _ _ _ _ fun _ _ => rfl

/-! ### Hops 2 & 3: Parameterized games `G₀` (`useSecret = true`) and `G₁` (`useSecret = false`) -/

/-- Honest-committer lifecycle in games `G₀` and `G₁`:
- `idle`: committer `0` has not yet committed;
- `pending b h r`: committer `0` committed to `(b, r)` with digest `h`, not yet revealed;
- `revealed b h r badAtReveal`: the opening `(b, r)` has been revealed and programmed into the
  random-oracle cache, recording whether `(b, r)` was already cached prior to reveal. -/
inductive HonestStatus : Type
  | idle
  | pending (b : Bool) (h : ℕ) (r : ℕ)
  | revealed (b : Bool) (h : ℕ) (r : ℕ) (badAtReveal : Bool)

/-- State of the parameterized honest-committer games `G₀` (`useSecret = true`) and
`G₁` (`useSecret = false`). -/
structure HonestState : Type where
  /-- Random-oracle association list excluding the unrevealed secret slot. -/
  cache : List (ROCommitQuery × ℕ) := []
  /-- Honest-committer lifecycle status. -/
  status : HonestStatus := .idle
  /-- Whether committer `0` has received `openCom`. -/
  opened : Bool := false
  /-- Honest receiver's local state. -/
  recState : ROReceiverState := .waiting

/-- Absorbing bad event separating `G₀` and `G₁`: the honest committer's pair `(b, r)` appeared in
the random-oracle cache before reveal. -/
@[expose] def badG (s : HonestState) : Prop :=
  match s.status with
  | .idle => False
  | .pending b _ r => (s.cache.lookup (b, r)).isSome = true
  | .revealed _ _ _ badF => badF = true

/-- An idle honest-committer state never satisfies `badG`. -/
@[simp, ro_commit_simps]
theorem not_badG_mk_idle (cache : List (ROCommitQuery × ℕ)) (opened : Bool)
    (recState : ROReceiverState) :
    ¬badG ⟨cache, .idle, opened, recState⟩ := id

/-- `badG` on a pending honest-committer state holds iff `(b, r)` is cached. -/
@[simp, ro_commit_simps]
theorem badG_mk_pending (cache : List (ROCommitQuery × ℕ)) (b : Bool) (h r : ℕ) (opened : Bool)
    (recState : ROReceiverState) :
    badG ⟨cache, .pending b h r, opened, recState⟩ ↔ (cache.lookup (b, r)).isSome = true :=
  Iff.rfl

/-- `badG` on a revealed honest-committer state equals its recorded `badAtReveal` flag. -/
@[simp, ro_commit_simps]
theorem badG_mk_revealed (cache : List (ROCommitQuery × ℕ)) (b : Bool) (h r : ℕ)
    (badF opened : Bool) (recState : ROReceiverState) :
    badG ⟨cache, .revealed b h r badF, opened, recState⟩ ↔ badF = true :=
  Iff.rfl

/-- Random-oracle query handler for `G₀` (`useSecret = true`) and `G₁` (`useSecret = false`). -/
@[expose] noncomputable def honestROEval (useSecret : Bool) (outBits : ℕ → ℕ) (κ : ℕ)
    (q : ROCommitQuery) (s : HonestState) : PMF (ℕ × HonestState) :=
  match s.cache.lookup q with
  | some v => PMF.pure (v, s)
  | none =>
    match s.status with
    | .pending b h r =>
      if useSecret && q == (b, r) then
        PMF.pure (h, { s with cache := (q, h) :: s.cache })
      else
        (dyadicSample outBits κ).eval.map fun v => (v, { s with cache := (q, v) :: s.cache })
    | _ =>
      (dyadicSample outBits κ).eval.map fun v => (v, { s with cache := (q, v) :: s.cache })

/-- One-step transition of games `G₀` (`useSecret = true`) and `G₁` (`useSecret = false`). -/
@[expose] noncomputable def honestStep (useSecret : Bool) (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : HonestState) : PMF (ROExecSpec q × HonestState) :=
  match q with
  | .inl (i, x) =>
    if i = 0 then
      match x, s.status with
      | .commit b, .idle =>
        (dyadicSample saltBits κ).eval.bind fun r =>
          if useSecret then
            match s.cache.lookup (b, r) with
            | some h =>
              PMF.pure (none, { s with status := .pending b h r, opened := false })
            | none =>
              (dyadicSample outBits κ).eval.map fun h =>
                (none, { s with status := .pending b h r, opened := false })
          else
            (dyadicSample outBits κ).eval.map fun h =>
              (none, { s with status := .pending b h r, opened := false })
      | .openCom, .pending _ _ _ =>
        PMF.pure (none, { s with opened := true })
      | .openCom, .revealed _ _ _ _ =>
        PMF.pure (none, { s with opened := true })
      | _, _ => PMF.pure (none, s)
    else
      if (1 : Fin 2) ∈ C then PMF.pure (none, s)
      else match x, s.recState with
        | .query, .committed _ => PMF.pure (some .receipt, s)
        | .query, .opened b => PMF.pure (some (.opened b), s)
        | _, _ => PMF.pure (none, s)
  | .inr (.inl _) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .readCommit)) =>
    match s.status with
    | .idle => PMF.pure (.inr (.inl (.commitMsg none)), s)
    | .pending _ h _ | .revealed _ h _ _ => PMF.pure (.inr (.inl (.commitMsg (some h))), s)
  | .inr (.inr (.inl .readOpen)) =>
    if s.opened then
      match s.status with
      | .pending b h r =>
        let badF := (s.cache.lookup (b, r)).isSome
        PMF.pure (.inr (.inl (.openMsg (some (b, r)))),
          { s with
            cache := ((b, r), h) :: s.cache
            status := .revealed b h r badF })
      | .revealed b _ r _ => PMF.pure (.inr (.inl (.openMsg (some (b, r)))), s)
      | .idle => PMF.pure (.inr (.inl (.openMsg none)), s)
    else PMF.pure (.inr (.inl (.openMsg none)), s)
  | .inr (.inr (.inl (.deliverCommit c))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match s.recState with
      | .waiting =>
        match s.status with
        | .pending _ h _ | .revealed _ h _ _ =>
          PMF.pure (.inr (.inl .ack),
            { s with recState := if c = h then .committed c else .waiting })
        | .idle => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (.deliverOpen o))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match s.recState with
      | .committed hRec =>
        if s.opened then
          match s.status with
          | .pending b h r =>
            let badF := (s.cache.lookup (b, r)).isSome
            let s₁ : HonestState :=
              { s with
                cache := ((b, r), h) :: s.cache
                status := .revealed b h r badF }
            if o = (b, r) then
              PMF.pure (.inr (.inl .ack),
                { s₁ with recState := if h = hRec then .opened b else .committed hRec })
            else PMF.pure (.inr (.inl .ack), s₁)
          | .revealed b h r _ =>
            if o = (b, r) then
              PMF.pure (.inr (.inl .ack),
                { s with recState := if h = hRec then .opened b else .committed hRec })
            else PMF.pure (.inr (.inl .ack), s)
          | .idle => PMF.pure (.inr (.inl .ack), s)
        else PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, q)))) =>
    if i ∈ C then
      (honestROEval useSecret outBits κ q s).map fun (v, s') => (.inr (.inr (.inl (some v))), s')
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr q))) =>
    (honestROEval useSecret outBits κ q s).map fun (v, s') => (.inr (.inr (.inr v)), s')

/-- A predicate on game states that depends only on the oracle cache and the committer status is
preserved by every step of `G₀` and of `G₁` once it is preserved by the three transitions that
change these two fields: the commitment (`hcommit`), the first reveal of the opening (`hreveal`)
and a random-oracle query (`hro`). -/
private theorem honestStep_preserves {P : HonestState → Prop} (useSecret : Bool)
    (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hcongr : ∀ s t : HonestState, P s → t.cache = s.cache → t.status = s.status → P t)
    (hcommit : ∀ (s : HonestState) (b : Bool) (h r : ℕ), s.status = .idle → P s →
      (useSecret = true → ∀ v, s.cache.lookup (b, r) = some v → v = h) →
      P { s with status := .pending b h r, opened := false })
    (hreveal : ∀ (s : HonestState) (b : Bool) (h r : ℕ), s.status = .pending b h r → P s →
      P { s with
        cache := ((b, r), h) :: s.cache
        status := .revealed b h r (s.cache.lookup (b, r)).isSome })
    (hro : ∀ q s, P s → ∀ x ∈ (honestROEval useSecret outBits κ q s).support, P x.2)
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : HonestState) (hs : P s) :
    ∀ x ∈ (honestStep useSecret saltBits outBits κ C q s).support, P x.2 := by
  intro ⟨a, s'⟩ hm
  obtain ⟨cache, status, opened, recState⟩ := s
  have hsame : ∀ t : HonestState, t.cache = cache → t.status = status → P t :=
    fun t => hcongr _ t hs
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨(_ | _ | c | o) | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rcases x with b | _ | _ <;> cases status
      · supp_cases hm [honestStep, ↓reduceIte] with ⟨r, -, ⟨-, hm⟩ | ⟨hu, h, -, rfl, rfl⟩⟩
        · cases hlook : cache.lookup (b, r) <;> supp_cases hm [hlook] <;>
            exact hcommit _ b _ r rfl hs (by grind)
        · exact hcommit _ b h r rfl hs (by grind)
      all_goals
        supp_cases hm [honestStep, ↓reduceIte]
        exact hsame _ rfl rfl
    · by_cases h1c : (1 : Fin 2) ∈ C <;> [skip; (cases x <;> cases recState)] <;>
        supp_cases hm [honestStep, ↓reduceIte, one_ne_zero, h1c] <;>
        exact hs
  · supp_cases hm [honestStep]
    exact hs
  · cases status <;> supp_cases hm [honestStep] <;> exact hs
  · cases opened <;> cases status
    case true.pending b h r =>
      supp_cases hm [honestStep, ↓reduceIte]
      exact hcongr _ _ (hreveal _ b h r rfl hs) rfl rfl
    all_goals
      supp_cases hm [honestStep, ↓reduceIte, Bool.false_eq_true]
      exact hs
  · by_cases h1c : (1 : Fin 2) ∈ C <;> [skip; (cases recState <;> cases status)] <;>
      supp_cases hm [honestStep, ↓reduceIte, h1c] <;>
      exact hsame _ rfl rfl
  · by_cases h1c : (1 : Fin 2) ∈ C <;>
      [skip; (cases recState <;> cases opened <;> cases status)]
    case neg.committed.true.pending b h r =>
      supp_cases hm [honestStep, ↓reduceIte, h1c] <;>
        exact hcongr _ _ (hreveal _ b h r rfl hs) rfl rfl
    all_goals supp_cases hm [honestStep, ↓reduceIte, h1c, Bool.false_eq_true] <;>
      exact hsame _ rfl rfl
  · supp_cases hm [honestStep] with ⟨-, ⟨v, s₁⟩, hm₁, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact hro q _ hs (v, s₁) hm₁
    · exact hs
  · supp_cases hm [honestStep] with ⟨⟨v, s₁⟩, hm₁, rfl, rfl⟩
    exact hro q _ hs (v, s₁) hm₁

private def repG0 (s : HonestState) : RealFnState :=
  let sC : CommitterState ℕ ROCommitQuery :=
    match s.status with
    | .idle => .idle
    | .pending b h r | .revealed b h r _ =>
      if s.opened then .opened h (b, r) else .committed h (b, r)
  let roFn : ROCommitQuery → Option ℕ :=
    match s.status with
    | .pending b h r => Function.update (RandomOracle.ofList s.cache) (b, r) (some h)
    | _ => RandomOracle.ofList s.cache
  ((sC, s.recState), roFn)

private def G0Inv (s : HonestState) : Prop :=
  match s.status with
  | .idle => True
  | .pending b h r => ∀ v, s.cache.lookup (b, r) = some v → v = h
  | .revealed b h r _ => s.cache.lookup (b, r) = some h

private theorem honestROEval_true_preserves {outBits : ℕ → ℕ} {κ : ℕ} {q : ROCommitQuery}
    {s : HonestState} (hinv : G0Inv s) :
    ∀ x ∈ (honestROEval true outBits κ q s).support, G0Inv x.2 := by
  intro ⟨v, s'⟩ hm
  cases hlook : s.cache.lookup q with
  | some v₀ =>
    supp_cases hm [honestROEval, hlook]
    exact hinv
  | none =>
    cases hst : s.status with
    | idle =>
      supp_cases hm [honestROEval, hlook, hst]
      trivial
    | pending b h r =>
      by_cases hq : q = (b, r)
      · subst hq
        supp_cases hm [honestROEval, hlook, hst, Bool.true_and, beq_self_eq_true, ↓reduceIte]
        simp [G0Inv, List.lookup]
      · supp_cases hm [honestROEval, hlook, hst, Bool.true_and, beq_iff_eq, hq, ↓reduceIte]
        simpa [G0Inv, hst, List.lookup, beq_false_of_ne (Ne.symm hq)] using hinv
    | revealed b h r badF =>
      supp_cases hm [honestROEval, hlook, hst]
      have hne : q ≠ (b, r) := by rintro rfl; simp [G0Inv, hst, hlook] at hinv
      simpa [G0Inv, hst, List.lookup, beq_false_of_ne (Ne.symm hne)] using hinv

/-- A random-oracle query of `G₀`, read through `repG0`, is the same query answered by
`RandomOracle.answer` on the cache function of `repG0 s`: the states of the two parties stay as
they are. The map `f` relabels the reply. -/
private theorem honestROEval_true_map_repG0 {β : Type} (outBits : ℕ → ℕ) (κ : ℕ) (f : ℕ → β)
    (q : ROCommitQuery) {s : HonestState} (hinv : G0Inv s) :
    (honestROEval true outBits κ q s).map (fun (v, s') => (f v, repG0 s')) =
      (RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) q (repG0 s).2).map
        (fun (v, roFn') => (f v, ((repG0 s).1, roFn'))) := by
  cases hlook : s.cache.lookup q with
  | some v =>
    cases hst : s.status with
    | idle | revealed _ _ _ _ =>
      simp only [honestROEval, hlook, repG0, hst, RandomOracle.answer, RandomOracle.ofList,
        PMF.pure_map]
    | pending b h r =>
      by_cases hq : q = (b, r)
      · subst hq
        simp only [G0Inv, hst] at hinv
        obtain rfl : v = h := hinv v hlook
        simp only [honestROEval, hlook, repG0, hst, RandomOracle.answer, Function.update_self,
          PMF.pure_map]
      · simp only [honestROEval, hlook, repG0, hst, RandomOracle.answer, RandomOracle.ofList,
          Function.update_of_ne hq, PMF.pure_map]
  | none =>
    cases hst : s.status with
    | idle | revealed _ _ _ _ =>
      simp only [honestROEval, hlook, hst, repG0, RandomOracle.answer, RandomOracle.ofList,
        PMF.map_comp, Function.comp_def, RandomOracle.ofList_cons]
    | pending b h r =>
      by_cases hq : q = (b, r)
      · subst hq
        simp only [honestROEval, hlook, hst, Bool.true_and, beq_self_eq_true, ↓reduceIte,
          repG0, RandomOracle.answer, Function.update_self, PMF.pure_map,
          RandomOracle.ofList_cons, Function.update_idem]
      · simp only [honestROEval, hlook, hst, Bool.true_and, beq_iff_eq, hq, ↓reduceIte,
          repG0, RandomOracle.answer, RandomOracle.ofList, Function.update_of_ne hq,
          PMF.map_comp, Function.comp_def, RandomOracle.ofList_cons, Function.update_comm hq]

/-- Game `G₀` (`honestStep true`) produces the same output distribution as `RealFn` on every
program. -/
private theorem g0_to_realFn {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp ROExecSpec α) :
    (ProbOracleComp.runWith (honestStep true saltBits outBits κ C) prog {}).map Prod.fst =
      (ProbOracleComp.runWith (realFnStep saltBits outBits κ C) prog
        ((.idle, .waiting), fun _ => none)).map Prod.fst := by
  refine ProbOracleComp.runWith_map_fst_of_invariant (honestStep true saltBits outBits κ C)
    (realFnStep saltBits outBits κ C) repG0 G0Inv
    (fun q s hinv a s' hm => honestStep_preserves true saltBits outBits κ C
      (fun s t h hc hst => by dsimp only [G0Inv] at h ⊢; rwa [hc, hst])
      (fun _ _ _ _ _ _ hh => hh rfl)
      (fun _ _ _ _ _ _ => by simp [G0Inv, List.lookup])
      (fun _ _ hinv => honestROEval_true_preserves hinv) q s hinv (a, s') hm)
    (fun q s hinv => ?_) prog {} trivial
  obtain ⟨cache, status, opened, recState⟩ := s
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rcases x with b | _ | _ <;> cases status
      · simp only [honestStep, realFnStep, repG0, ↓reduceIte, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun r => ?_)
        cases hlook : cache.lookup (b, r) with
        | some h =>
          have hhit : RandomOracle.ofList cache (b, r) = some h := hlook
          simp only [RandomOracle.answer, hhit, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
          rw [← hhit, Function.update_eq_self]
        | none =>
          simp only [RandomOracle.answer, RandomOracle.ofList, hlook, PMF.map_comp]
          rfl
      all_goals cases opened <;>
        simp only [honestStep, realFnStep, repG0, ↓reduceIte, Bool.false_eq_true, PMF.pure_map]
    · by_cases h1c : (1 : Fin 2) ∈ C <;> [skip; (cases x <;> cases recState)] <;>
        simp only [honestStep, realFnStep, repG0, one_ne_zero, h1c, ↓reduceIte, PMF.pure_map]
  · simp only [honestStep, realFnStep, PMF.pure_map]
  · cases q with
    | readCommit | readOpen =>
      cases status <;> cases opened <;>
        simp only [honestStep, realFnStep, repG0, Bool.false_eq_true, ↓reduceIte, PMF.pure_map,
          RandomOracle.ofList_cons]
    | deliverCommit c =>
      by_cases h1c : (1 : Fin 2) ∈ C <;>
        [skip; (cases recState <;> cases status <;> cases opened)] <;>
        simp only [honestStep, realFnStep, repG0, h1c, Bool.false_eq_true, ↓reduceIte,
          PMF.pure_map]
    | deliverOpen o =>
      by_cases h1c : (1 : Fin 2) ∈ C <;>
        [skip; (cases recState <;> cases opened <;> cases status)]
      case neg.committed.true.pending b h r =>
        by_cases hoo : o = (b, r) <;>
          simp only [honestStep, realFnStep, repG0, h1c, hoo, ↓reduceIte, PMF.pure_map,
            RandomOracle.answer, Function.update_self, RandomOracle.ofList_cons]
      case neg.committed.true.revealed b h r _ =>
        have hhit : RandomOracle.ofList cache (b, r) = some h := hinv
        by_cases hoo : o = (b, r) <;>
          simp only [honestStep, realFnStep, repG0, h1c, hoo, ↓reduceIte, PMF.pure_map,
            RandomOracle.answer, hhit]
      all_goals
        simp only [honestStep, realFnStep, repG0, h1c, Bool.false_eq_true, ↓reduceIte,
          PMF.pure_map]
  · by_cases hi : i ∈ C
    · simp only [honestStep, realFnStep, hi, ↓reduceIte, PMF.map_comp]
      exact honestROEval_true_map_repG0 outBits κ (fun v => (.inr (.inr (.inl (some v))) :
        RoutedNetR CommitmentOutput ROCommitFullNetR)) q hinv
    · simp only [honestStep, realFnStep, hi, ↓reduceIte, PMF.pure_map]
  · simp only [honestStep, realFnStep, PMF.map_comp]
    exact honestROEval_true_map_repG0 outBits κ (fun v => (.inr (.inr (.inr v)) :
      RoutedNetR CommitmentOutput ROCommitFullNetR)) q hinv

/-- **Bridge from the real execution to `G₀`.** When the committer is honest (`0 ∉ C`), the
output of the environment in the real execution of `roCommitProtocol` with the dummy adversary
has the distribution of its output in the game `G₀` (`honestStep true`) started in the initial
state. -/
theorem real_to_g0 (saltBits outBits : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C Z κ z).eval =
      (ProbOracleComp.runWith (honestStep true saltBits outBits κ C) (Z κ z) {}).map Prod.fst :=
  (real_to_realFn saltBits outBits h0 Z κ z).trans
    (g0_to_realFn saltBits outBits κ C (Z κ z)).symm

private theorem honestROEval_absorb (useSecret : Bool) (outBits : ℕ → ℕ) (κ : ℕ)
    (q : ROCommitQuery) (s : HonestState) (hs : badG s) :
    ∀ x ∈ (honestROEval useSecret outBits κ q s).support, badG x.2 := by
  intro ⟨v, s'⟩ hm
  obtain ⟨cache, status, opened, recState⟩ := s
  cases hlook : cache.lookup q with
  | some _ =>
    supp_cases hm [honestROEval, hlook]
    exact hs
  | none =>
    cases status with
    | idle => exact absurd hs (not_badG_mk_idle _ _ _)
    | revealed b h r badF =>
      supp_cases hm [honestROEval, hlook]
      simpa [ro_commit_simps] using hs
    | pending b h r =>
      have hne : q ≠ (b, r) := by rintro rfl; simp [ro_commit_simps, hlook] at hs
      supp_cases hm [honestROEval, hlook, beq_false_of_ne hne, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      simpa [ro_commit_simps, List.lookup, beq_false_of_ne (Ne.symm hne)] using hs

/-- The bad event is absorbing: every step of `G₀` and of `G₁` preserves `badG`. -/
private theorem honestStep_absorb (useSecret : Bool) (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : HonestState) (hs : badG s) :
    ∀ x ∈ (honestStep useSecret saltBits outBits κ C q s).support, badG x.2 :=
  honestStep_preserves useSecret saltBits outBits κ C
    (fun s t h hc hst => by dsimp only [badG] at h ⊢; rwa [hc, hst])
    (fun s _ _ _ hst hbad _ => by simp [badG, hst] at hbad)
    (fun s _ _ _ hst hbad => by simpa [badG, hst] using hbad)
    (honestROEval_absorb useSecret outBits κ) q s hs

private theorem apply_eq_zero_of_support_badG {α : Type} {μ : PMF (α × HonestState)} {a : α}
    {s' : HonestState} (hs' : ¬badG s') (h : ∀ x ∈ μ.support, badG x.2) : μ (a, s') = 0 :=
  (PMF.apply_eq_zero_iff _ _).mpr fun hm => hs' (h _ hm)

private theorem honestROEval_agree (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    (s : HonestState) (a : ℕ) (s' : HonestState) (hs' : ¬badG s') :
    honestROEval false outBits κ q s (a, s') = honestROEval true outBits κ q s (a, s') := by
  cases hlook : s.cache.lookup q with
  | some v => simp [honestROEval, hlook]
  | none =>
    cases hst : s.status with
    | idle | revealed _ _ _ _ => simp [honestROEval, hlook, hst]
    | pending b h r =>
      by_cases hq : q = (b, r)
      · subst hq
        have hbad (u : Bool) : honestROEval u outBits κ (b, r) s (a, s') = 0 :=
          apply_eq_zero_of_support_badG hs' fun _ hm => by
            cases u <;> supp_cases hm [honestROEval, hlook, hst, Bool.false_and, Bool.true_and,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] <;> simp [badG, List.lookup]
        rw [hbad false, hbad true]
      · simp [honestROEval, hlook, hst, beq_false_of_ne hq]

/-- The oracle handlers of `G₁` and `G₀` give the same mass to every outcome whose state is not
bad, also when the reply is relabeled by `f`. -/
private theorem honestROEval_map_agree {β : Type} (outBits : ℕ → ℕ) (κ : ℕ) (f : ℕ → β)
    (q : ROCommitQuery) (s : HonestState) (a : β) (s' : HonestState) (hs' : ¬badG s') :
    ((honestROEval false outBits κ q s).map fun (v, s₁) => (f v, s₁)) (a, s') =
      ((honestROEval true outBits κ q s).map fun (v, s₁) => (f v, s₁)) (a, s') := by
  simp only [PMF.map_apply]
  refine tsum_congr fun ⟨v, s₁⟩ => ?_
  by_cases heq : (a, s') = (f v, s₁)
  · obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    rw [honestROEval_agree outBits κ q s v s' hs']
  · simp [heq]

/-- Games `G₁` (`honestStep false`) and `G₀` (`honestStep true`) are identical until `badG`. -/
theorem g1_g0_identicalUntilBad (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    ProbOracleComp.IdenticalUntilBad
      (honestStep false saltBits outBits κ C) (honestStep true saltBits outBits κ C) badG := by
  refine ProbOracleComp.identicalUntilBad_iff.mpr ⟨?_, honestStep_absorb false saltBits outBits κ C,
    honestStep_absorb true saltBits outBits κ C⟩
  intro q s _ a s' hs'
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x with
      | commit b =>
        cases hst : s.status with
        | idle =>
          simp only [honestStep, ↓reduceIte, hst, PMF.bind_apply]
          refine tsum_congr fun r => ?_
          cases hlook : s.cache.lookup (b, r) with
          | none => simp
          | some h =>
            have h0 : ((dyadicSample outBits κ).eval.map fun h' =>
                ((none : Option CommitmentOutput),
                  { s with status := .pending b h' r, opened := false })) (a, s') = 0 :=
              apply_eq_zero_of_support_badG hs' fun _ hm => by supp_cases hm; simp [badG, hlook]
            have h1 : (PMF.pure ((none : Option CommitmentOutput),
                { s with status := .pending b h r, opened := false })) (a, s') = 0 :=
              apply_eq_zero_of_support_badG hs' fun _ hm => by supp_cases hm; simp [badG, hlook]
            simp [h0, h1]
        | pending _ _ _ | revealed _ _ _ _ => simp [honestStep, hst]
      | openCom | query => cases hst : s.status <;> simp [honestStep, hst]
    · simp [honestStep]
  · simp [honestStep]
  · cases q <;> simp [honestStep]
  · by_cases hi : i ∈ C
    · simp only [honestStep, hi, ↓reduceIte]
      exact honestROEval_map_agree outBits κ (fun v => (.inr (.inr (.inl (some v))) :
        RoutedNetR CommitmentOutput ROCommitFullNetR)) q s a s' hs'
    · simp [honestStep, hi]
  · simp only [honestStep]
    exact honestROEval_map_agree outBits κ (fun v => (.inr (.inr (.inr v)) :
      RoutedNetR CommitmentOutput ROCommitFullNetR)) q s a s' hs'

end Cslib.Crypto.Protocols.UC.ROCommitmentInternal

end
