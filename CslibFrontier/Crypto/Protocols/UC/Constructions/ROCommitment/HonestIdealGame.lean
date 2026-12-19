/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.HonestGames
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Honest-Committer Game `G₂` for the Random-Oracle Commitment

Third game of the chain that proves `roCommitProtocol` secure when the committer is honest
(`0 ∉ C`); `HonestGames.lean` has the games `G₀` and `G₁`. The game `G₂` (`g2Step`) is the ideal
execution of `fcom` with the simulator `roCommitSim`, written as one step function on the pair of
the simulator state and the functionality state, with one ghost bit added. The bit records
whether the opening `(b, r)` was in the simulated oracle cache when the simulator sampled and
recorded it; no step reads it.

`G₂` is linked to both of its neighbours:

* `g2_to_ideal`: without the ghost bit, `G₂` is the ideal execution.
* `g2_simulates_g1`: `G₂` simulates `G₁` along `g2Relate`. A state of `G₂` determines a
  distribution on states of `G₁`, which samples what the simulator has not recorded yet: the
  salt if no opening is recorded, and the digest if no digest is recorded. Recording is not
  disclosure. Once the committer has committed, the simulator records a digest when it first
  answers `readCommit` or judges a `deliverCommit` for the honest receiver; once the committer
  has opened, it records an opening (and a digest, if none is recorded) when it first answers
  `readOpen` or judges a `deliverOpen`. A delivery makes it record its fresh value even if the
  delivered one does not match, and the reply is `ack` either way. The simulation holds on the
  states that satisfy `G2Inv`; the initial state does (`g2Inv_init`), and every step preserves
  the invariant (`g2Step_preserves_inv`).

`HonestCommitter.lean` bounds the probability of the bad event of `G₁` through `g2Relate` and
states the result. The declarations of this module serve that proof only and are in the namespace
`Cslib.Crypto.Protocols.UC.ROCommitmentInternal`. All statements here are about this library's
call-bounded execution model; see the scope and model notes of `ROCommitment.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.G2State`,
  `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.g2Step`: the state and the step function of
  `G₂`.
* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.G2Inv`: the invariant relating the simulator
  state to the state of the functionality.
* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.g2Relate`: the distribution on states of `G₁`
  given by a state of `G₂`, with the translation
  `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.simRecToRO` of receiver states.

## Main results

* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.g2Inv_init`,
  `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.g2Step_preserves_inv`: the invariant holds in
  the initial state and is preserved by every step.
* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.g2_to_ideal`: `G₂` has the output distribution
  of the ideal execution.
* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.g2_simulates_g1`: running a program against
  `G₂` and then sampling a state of `G₁` with `g2Relate` is running the program against `G₁`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ROCommitmentInternal

open Polynomial Probability
open scoped ENNReal NNReal

/-! ### The game `G₂` -/

/-- State of the ghost-instrumented ideal game `G₂`, pairing the simulator and ideal commitment
functionality states with the ghost bit `badAtReveal`, set when the simulator records the
opening. -/
structure G2State : Type where
  /-- Simulator state. -/
  sim : ROCommitSimState := {}
  /-- Ideal commitment functionality state. -/
  fcomState : CommitmentState := .idle
  /-- Ghost bit: whether the sampled `(b, r)` was in the cache when the simulator recorded it. -/
  badAtReveal : Bool := false

/-- Single-step handler of the ghost-instrumented ideal game `G₂` for honest committer `0 ∉ C`. -/
@[expose] noncomputable def g2Step (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : G2State) : PMF (ROExecSpec q × G2State) :=
  match q with
  | .inl (i, x) =>
    if i = 0 then
      match x, s.fcomState with
      | .commit b, .idle => PMF.pure (none, { s with fcomState := .committed b false })
      | .openCom, .active b ph =>
        PMF.pure (none, { s with fcomState := .active b { ph with opened := true } })
      | _, _ => PMF.pure (none, s)
    else
      if (1 : Fin 2) ∈ C then PMF.pure (none, s)
      else match x, s.fcomState with
        | .query, .active b ph =>
          if ph.openDelivered then PMF.pure (some (.opened b), s)
          else if ph.recDelivered then PMF.pure (some .receipt, s)
          else PMF.pure (none, s)
        | _, _ => PMF.pure (none, s)
  | .inr (.inl _) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .readCommit)) =>
    match s.sim.simCommit with
    | some h => PMF.pure (.inr (.inl (.commitMsg (some h))), s)
    | none =>
      match s.fcomState with
      | .idle => PMF.pure (.inr (.inl (.commitMsg none)), s)
      | .active _ _ =>
        (dyadicSample outBits κ).eval.map fun h =>
          (.inr (.inl (.commitMsg (some h))), { s with sim := { s.sim with simCommit := some h } })
  | .inr (.inr (.inl .readOpen)) =>
    match s.sim.simOpen with
    | some o => PMF.pure (.inr (.inl (.openMsg (some o))), s)
    | none =>
      match s.fcomState with
      | .active b ph =>
        if ph.opened then
          match s.sim.simCommit with
          | some h =>
            (dyadicSample saltBits κ).eval.map fun r =>
              (.inr (.inl (.openMsg (some (b, r)))),
                { s with
                  sim := { s.sim with cache := ((b, r), h) :: s.sim.cache, simOpen := some (b, r) }
                  badAtReveal := (s.sim.cache.lookup (b, r)).isSome })
          | none =>
            (dyadicSample outBits κ).eval.bind fun h =>
              (dyadicSample saltBits κ).eval.map fun r =>
                (.inr (.inl (.openMsg (some (b, r)))),
                  { s with
                    sim := { s.sim with
                      cache := ((b, r), h) :: s.sim.cache
                      simCommit := some h
                      simOpen := some (b, r) }
                    badAtReveal := (s.sim.cache.lookup (b, r)).isSome })
        else PMF.pure (.inr (.inl (.openMsg none)), s)
      | .idle => PMF.pure (.inr (.inl (.openMsg none)), s)
  | .inr (.inr (.inl (.deliverCommit c))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match s.sim.recState with
      | .waiting =>
        match s.sim.simCommit with
        | some h =>
          if c = h then
            let sF' : CommitmentState :=
              match s.fcomState with
              | .active b ph => .active b { ph with recDelivered := true }
              | .idle => .idle
            PMF.pure (.inr (.inl .ack),
              { s with sim := { s.sim with recState := .committed c }, fcomState := sF' })
          else PMF.pure (.inr (.inl .ack), s)
        | none =>
          match s.fcomState with
          | .active b ph =>
            (dyadicSample outBits κ).eval.map fun h =>
              let sim₁ := { s.sim with simCommit := some h }
              if c = h then
                (.inr (.inl .ack),
                  { s with
                    sim := { sim₁ with recState := .committed c }
                    fcomState := .active b { ph with recDelivered := true } })
              else (.inr (.inl .ack), { s with sim := sim₁ })
          | .idle => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (.deliverOpen o))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match s.sim.recState with
      | .committed hRec =>
        match s.sim.simOpen with
        | some o' =>
          if o = o' then
            let sF' : CommitmentState :=
              match s.fcomState with
              | .active b ph =>
                if ph.opened && ph.recDelivered then
                  .active b { ph with openDelivered := true }
                else .active b ph
              | .idle => .idle
            PMF.pure (.inr (.inl .ack),
              { s with sim := { s.sim with recState := .opened }, fcomState := sF' })
          else PMF.pure (.inr (.inl .ack), s)
        | none =>
          match s.fcomState with
          | .active b ph =>
            if ph.opened then
              (dyadicSample saltBits κ).eval.map fun r =>
                let sim₁ : ROCommitSimState :=
                  { s.sim with
                    cache := ((b, r), hRec) :: s.sim.cache
                    simOpen := some (b, r) }
                let badF := (s.sim.cache.lookup (b, r)).isSome
                if o = (b, r) then
                  let sF' : CommitmentState :=
                    if ph.opened && ph.recDelivered then
                      .active b { ph with openDelivered := true }
                    else .active b ph
                  (.inr (.inl .ack),
                    { sim := { sim₁ with recState := .opened }
                      fcomState := sF'
                      badAtReveal := badF })
                else (.inr (.inl .ack), { s with sim := sim₁, badAtReveal := badF })
            else PMF.pure (.inr (.inl .ack), s)
          | .idle => PMF.pure (.inr (.inl .ack), s)
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, q)))) =>
    if i ∈ C then
      (memoize (fun _ => (dyadicSample outBits κ).eval) q s.sim.cache).map fun (v, cache') =>
        (.inr (.inr (.inl (some v))), { s with sim := { s.sim with cache := cache' } })
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr q))) =>
    (memoize (fun _ => (dyadicSample outBits κ).eval) q s.sim.cache).map fun (v, cache') =>
      (.inr (.inr (.inr v)), { s with sim := { s.sim with cache := cache' } })

/-! ### The invariant of `G₂` -/

/-- Reachable state invariant of `G₂` relating the simulator state to the state of the ideal
functionality. -/
structure G2Inv (s : G2State) : Prop where
  /-- Before the commitment the simulator has recorded nothing, and its receiver waits. -/
  idle : s.fcomState = .idle →
    s.sim.simCommit = none ∧ s.sim.simOpen = none ∧ s.sim.recState = .waiting
  /-- No opening is recorded before the committer has opened. -/
  simOpen_none : ∀ {b ph}, s.fcomState = .active b ph → ph.opened = false → s.sim.simOpen = none
  /-- A recorded opening carries the committed bit, and a digest is recorded with it. -/
  simOpen_some : ∀ {b ph o}, s.fcomState = .active b ph → s.sim.simOpen = some o →
    o.1 = b ∧ ∃ h, s.sim.simCommit = some h
  /-- While the simulated receiver waits, nothing has been delivered to the receiver. -/
  waiting : ∀ {b ph}, s.fcomState = .active b ph → s.sim.recState = .waiting →
    ph.recDelivered = false ∧ ph.openDelivered = false
  /-- A digest that the simulated receiver has accepted is the recorded one; the receipt has
  been delivered, and the opening has not. -/
  committed : ∀ {b ph hRec}, s.fcomState = .active b ph → s.sim.recState = .committed hRec →
    s.sim.simCommit = some hRec ∧ ph.recDelivered = true ∧ ph.openDelivered = false
  /-- Once the simulated receiver has accepted the opening, the opening has been delivered. -/
  opened : ∀ {b ph}, s.fcomState = .active b ph → s.sim.recState = .opened →
    ph.openDelivered = true

/-- The initial state of `G₂` satisfies the invariant. -/
theorem g2Inv_init : G2Inv {} :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, nofun, nofun, nofun, nofun, nofun⟩

/-- Under the invariant, an active state without a recorded digest has no recorded opening. -/
private theorem G2Inv.simOpen_none_of_simCommit_none {s : G2State} {b : Bool}
    {ph : CommitmentPhase} (hinv : G2Inv s) (hf : s.fcomState = .active b ph)
    (hsc : s.sim.simCommit = none) : s.sim.simOpen = none := by
  cases hso : s.sim.simOpen with
  | none => rfl
  | some o =>
    obtain ⟨-, h, hh⟩ := hinv.simOpen_some hf hso
    exact nomatch hsc.symm.trans hh

section Transitions

variable {sim : ROCommitSimState} {b : Bool} {ph : CommitmentPhase} {bad : Bool}

/-- The invariant of `G₂` does not depend on the simulated oracle cache. -/
private theorem G2Inv.cache {fs : CommitmentState} (hinv : G2Inv ⟨sim, fs, bad⟩)
    (cache : List (ROCommitQuery × ℕ)) : G2Inv ⟨{ sim with cache := cache }, fs, bad⟩ :=
  ⟨hinv.idle, hinv.simOpen_none, hinv.simOpen_some, hinv.waiting, hinv.committed, hinv.opened⟩

/-- The invariant of `G₂` survives the recording of a digest in an active state that has
none. -/
private theorem G2Inv.record (hinv : G2Inv ⟨sim, .active b ph, bad⟩) (hsc : sim.simCommit = none)
    (h : ℕ) : G2Inv ⟨{ sim with simCommit := some h }, .active b ph, bad⟩ where
  idle := nofun
  simOpen_none := hinv.simOpen_none
  simOpen_some hf ho := ⟨(hinv.simOpen_some hf ho).1, _, rfl⟩
  waiting := hinv.waiting
  committed hf hr := nomatch hsc.symm.trans (hinv.committed hf hr).1
  opened := hinv.opened

/-- The invariant of `G₂` survives a delivery to the simulated receiver, which leaves the state
`waiting` for `rs`, if the new delivery flags `rd` and `od` agree with `rs`. -/
private theorem G2Inv.deliver {rs : ROCommitSimRec} {rd od : Bool}
    (hinv : G2Inv ⟨sim, .active b ph, bad⟩) (hrs : rs ≠ .waiting)
    (hcommitted : ∀ c, rs = .committed c → sim.simCommit = some c ∧ rd = true ∧ od = false)
    (hopened : rs = .opened → od = true) :
    G2Inv ⟨{ sim with recState := rs }, .active b ⟨ph.opened, rd, od⟩, bad⟩ where
  idle := nofun
  simOpen_none | rfl => hinv.simOpen_none (ph := ph) rfl
  simOpen_some | rfl => hinv.simOpen_some rfl
  waiting | rfl, hr => absurd hr hrs
  committed | rfl, hr => hcommitted _ hr
  opened | rfl, hr => hopened hr

/-- The invariant of `G₂` survives the acceptance of the recorded digest `c` by a waiting
receiver, which delivers the receipt. -/
private theorem G2Inv.accept {c : ℕ} (hinv : G2Inv ⟨sim, .active b ph, bad⟩)
    (hrec : sim.recState = .waiting) (hsc : sim.simCommit = some c) :
    G2Inv ⟨{ sim with recState := .committed c }, .active b { ph with recDelivered := true },
      bad⟩ :=
  hinv.deliver nofun (fun | _, rfl => ⟨hsc, rfl, (hinv.waiting rfl hrec).2⟩) nofun

/-- The invariant of `G₂` survives the recording of the opening `(b, r)` once the committer has
opened, together with the digest `h`, which is the one recorded before if there was one
(`hh`); the oracle cache and the ghost bit may change. -/
private theorem G2Inv.reveal {h : ℕ} (hinv : G2Inv ⟨sim, .active b ph, bad⟩)
    (hop : ph.opened = true) (hh : sim.simCommit.getD h = h) (r : ℕ)
    (cache : List (ROCommitQuery × ℕ)) (bad' : Bool) :
    G2Inv ⟨{ sim with cache := cache, simCommit := some h, simOpen := some (b, r) },
      .active b ph, bad'⟩ where
  idle := nofun
  simOpen_none | rfl, hop' => nomatch hop.symm.trans hop'
  simOpen_some | rfl, rfl => ⟨rfl, _, rfl⟩
  waiting := hinv.waiting
  committed hf hr := by
    obtain ⟨hc, hd⟩ := hinv.committed hf hr
    rw [hc] at hh
    exact ⟨congrArg some hh.symm, hd⟩
  opened := hinv.opened

/-- The invariant of `G₂` survives the acceptance of the opening by the simulated receiver,
which delivers the opening. -/
private theorem G2Inv.acceptOpen (hinv : G2Inv ⟨sim, .active b ph, bad⟩) :
    G2Inv ⟨{ sim with recState := .opened }, .active b { ph with openDelivered := true },
      bad⟩ :=
  hinv.deliver nofun nofun fun _ => rfl

end Transitions

/-- Every step of `G₂` preserves the invariant `G2Inv`. -/
theorem g2Step_preserves_inv (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : G2State) (hinv : G2Inv s) :
    ∀ x ∈ (g2Step saltBits outBits κ C q s).support, G2Inv x.2 := by
  intro ⟨a, s'⟩ hm
  obtain ⟨⟨cache, sc, so, rs, ex⟩, fs, bad⟩ := s
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x <;> cases fs
      case commit.idle b =>
        obtain ⟨rfl, rfl, rfl⟩ := hinv.idle rfl
        supp_cases hm [g2Step, ↓reduceIte]
        exact ⟨nofun, fun _ _ => rfl, fun _ => nofun, fun | rfl, _ => ⟨rfl, rfl⟩,
          fun _ => nofun, fun _ => nofun⟩
      case openCom.active b ph =>
        supp_cases hm [g2Step, ↓reduceIte]
        exact ⟨nofun, fun | rfl => nofun, fun | rfl => hinv.simOpen_some rfl,
          fun | rfl => hinv.waiting (ph := ph) rfl, fun | rfl => hinv.committed (ph := ph) rfl,
          fun | rfl => hinv.opened (ph := ph) rfl⟩
      all_goals
        supp_cases hm [g2Step, ↓reduceIte]
        exact hinv
    · by_cases h1c : (1 : Fin 2) ∈ C <;> [skip; (cases x <;> cases fs)] <;>
        supp_cases hm [g2Step, ↓reduceIte, one_ne_zero, h1c] <;>
        exact hinv
  · supp_cases hm [g2Step]
    exact hinv
  · rcases fs with _ | ⟨b, ⟨op, rd, od⟩⟩
    · -- With an idle functionality the simulator has recorded nothing, and no network query
      -- changes the state.
      obtain ⟨rfl, rfl, rfl⟩ := hinv.idle rfl
      cases q <;> supp_cases hm [g2Step] <;> exact hinv
    cases q with
    | readCommit =>
      cases sc <;> supp_cases hm [g2Step]
      exacts [hinv.record rfl _, hinv]
    | readOpen =>
      rcases so with _ | o' <;> [cases op; skip]
      case none.true =>
        cases sc <;> supp_cases hm [g2Step, ↓reduceIte] <;> exact hinv.reveal rfl rfl _ _ _
      all_goals
        supp_cases hm [g2Step, Bool.false_eq_true, ↓reduceIte]
        exact hinv
    | deliverCommit c =>
      by_cases h1c : (1 : Fin 2) ∈ C <;> [skip; cases rs]
      case neg.waiting =>
        rcases sc with _ | h
        · supp_cases hm [g2Step, h1c, ↓reduceIte] with ⟨h, -, hm⟩
          by_cases hch : c = h <;> simp only [hch, ↓reduceIte, Prod.mk.injEq] at hm <;>
            obtain ⟨-, rfl⟩ := hm
          · exact (hinv.record rfl h).accept rfl rfl
          · exact hinv.record rfl h
        · supp_cases hm [g2Step, h1c, ↓reduceIte]
          exacts [hinv.accept rfl rfl, hinv]
      all_goals
        supp_cases hm [g2Step, h1c, ↓reduceIte]
        exact hinv
    | deliverOpen o =>
      by_cases h1c : (1 : Fin 2) ∈ C <;> [skip; cases rs]
      case neg.committed hRec =>
        obtain ⟨rfl, rfl, -⟩ := hinv.committed rfl rfl
        rcases so with _ | o'
        · cases op
          · supp_cases hm [g2Step, h1c, Bool.false_eq_true, ↓reduceIte]
            exact hinv
          · supp_cases hm [g2Step, h1c, Bool.and_self, ↓reduceIte] with ⟨r, -, hm⟩
            by_cases hoo : o = (b, r) <;> simp only [hoo, ↓reduceIte, Prod.mk.injEq] at hm <;>
              obtain ⟨-, rfl⟩ := hm
            · exact (hinv.reveal rfl rfl r _ _).acceptOpen
            · exact hinv.reveal rfl rfl r _ _
        · obtain rfl : op = true :=
            (Bool.eq_false_or_eq_true _).resolve_right fun h => nomatch hinv.simOpen_none rfl h
          supp_cases hm [g2Step, h1c, Bool.and_self, ↓reduceIte]
          exacts [hinv.acceptOpen, hinv]
      all_goals
        supp_cases hm [g2Step, h1c, ↓reduceIte]
        exact hinv
  · by_cases hi : i ∈ C <;> supp_cases hm [g2Step, hi, ↓reduceIte]
    exacts [hinv.cache _, hinv]
  · supp_cases hm [g2Step]
    exact hinv.cache _

/-! ### `G₂` is the ideal execution -/

/-- The run of a program of the simulator against the commitment functionality behind its
routing, as an activation of the ideal execution returns it. -/
private noncomputable abbrev idealRun {σA α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))) (α × σA))
    (sF : CommitmentState) : PMF (α × σA × CommitmentState) :=
  (Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
    (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput) prog) sF)).map
    (Equiv.prodAssoc α σA CommitmentState)

section IdealRun

variable {σA α : Type} {κ : ℕ} {C : Finset (Fin 2)}

/-- A simulator activation that returns without asking the functionality leaves the state of
the functionality as it is. -/
private theorem idealRun_pure (a : α) (sA : σA) (sF : CommitmentState) :
    idealRun κ C (pure (a, sA)) sF = PMF.pure (a, (sA, sF)) := by
  uc_norm [idealRun]

/-- The simulator asks the functionality on its backdoor and goes on with the reply: the
functionality takes the pure step `ValComState.stepBackdoor`. -/
private theorem idealRun_backdoor (q : CommitmentBackdoor)
    (k : RoutedNetR CommitmentOutput (Option CommitmentOutput) →
      ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput))) (α × σA))
    (sF : CommitmentState) :
    idealRun κ C (queryNet (.inr q) >>= k) sF =
      idealRun κ C (k (.inr (sF.stepBackdoor q).1)) (sF.stepBackdoor q).2 := by
  refine congrArg (PMF.map _) ?_
  refine (Machine.closeEval_runFrom_liftRightProgram_bind
    (partySpec 2 CommitmentInput CommitmentOutput) (corruptRouter C (fcom.toProtocol κ C))
    (queryNet (.inr q)) k sF).trans ?_
  rw [closeEval_ideal_queryNet_inr fcom κ C q sF]
  uc_norm [fcom, fcomVal, StateT.run]

/-- The simulator draws a private sample and goes on with it: the functionality is not asked. -/
private theorem idealRun_sample {β : Type} (d : ProbComp β)
    (k : β → ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))) (α × σA))
    (sF : CommitmentState) :
    idealRun κ C (ProbOracleComp.sample d >>= k) sF =
      d.eval.bind fun v => idealRun κ C (k v) sF := by
  uc_norm [idealRun]

/-- The simulator asks the functionality on its backdoor only if `c` holds, and returns in
either case. -/
private theorem idealRun_ite_backdoor (c : Prop) [Decidable c] (q : CommitmentBackdoor)
    (x y : α × σA) (sF : CommitmentState) :
    idealRun κ C (if c then queryNet (.inr q) >>= fun _ => pure x else pure y) sF =
      PMF.pure (if c then (x.1, x.2, (sF.stepBackdoor q).2) else (y.1, y.2, sF)) := by
  split_ifs
  · exact (idealRun_backdoor q _ sF).trans (idealRun_pure x.1 x.2 _)
  · exact idealRun_pure y.1 y.2 sF

end IdealRun

/-- Without its final state, `G₂` is the ideal execution: when the committer is honest
(`0 ∉ C`), a run of the environment against `g2Step` from the initial state has the output
distribution of the execution of `fcom` with the simulator `roCommitSim`. -/
theorem g2_to_ideal (saltBits outBits : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (ProbOracleComp.runWith (g2Step saltBits outBits κ C) (Z κ z) {}).map Prod.fst =
      (exec fcom.toProtocol (roCommitSim saltBits outBits) C Z κ z).eval := by
  rw [exec, SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_ideal_init saltBits outBits κ C)]
  refine ProbOracleComp.runWith_map_fst_of_invariant (g2Step saltBits outBits κ C)
    (fun q st => Machine.closeEval (((execMachine fcom.toProtocol
      (roCommitSim saltBits outBits) κ C).handle q).run st))
    (fun s : G2State => (s.sim, s.fcomState)) (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun q s _ => ?_) (Z κ z) {} trivial
  obtain ⟨⟨cache, sc, so, rs, ex⟩, fs, bad⟩ := s
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine Eq.trans ?_
        (closeEval_ideal_handle_inl_of_notMem saltBits outBits κ C h0 x _ _).symm
      cases x <;> cases fs <;> uc_norm [g2Step, ↓reduceIte, ValComState.stepInput]
    · by_cases h1c : (1 : Fin 2) ∈ C
      · uc_norm [execMachine_handle_inl_of_mem _ _ _ _ h1c, g2Step, one_ne_zero, h1c, ↓reduceIte]
      · refine Eq.trans ?_
          (closeEval_ideal_handle_inl_of_notMem saltBits outBits κ C h1c x _ _).symm
        rcases fs with _ | ⟨b, ⟨op, _ | _, _ | _⟩⟩ <;> cases x <;>
          uc_norm [g2Step, one_ne_zero, h1c, ↓reduceIte, Bool.false_eq_true,
            ValComState.stepInput, ValComState.receiverView]
  · uc_norm [g2Step]
  · refine Eq.trans ?_ (closeEval_ideal_handle_inr saltBits outBits κ C _ _ _).symm
    change _ = idealRun (σA := ROCommitSimState) κ C
      ((roCommitSim saltBits outBits κ C).handle (.inr (.inl q)) ⟨cache, sc, so, rs, ex⟩) fs
    cases q with
    | readCommit =>
      cases sc <;> rcases fs with _ | ⟨b, ⟨_ | _, rd, od⟩⟩ <;>
        simp only [g2Step, roCommitSim, h0, ↓reduceIte, idealRun_backdoor, idealRun_sample,
          idealRun_pure, ValComState.stepBackdoor, ValComState.backdoorView, Bool.false_eq_true,
          PMF.map, pmf_norm] <;>
        rfl
    | readOpen =>
      cases so <;> cases sc <;> rcases fs with _ | ⟨b, ⟨_ | _, rd, od⟩⟩ <;>
        simp only [g2Step, roCommitSim, h0, ↓reduceIte, idealRun_backdoor, idealRun_sample,
          idealRun_pure, ValComState.stepBackdoor, ValComState.backdoorView, Bool.false_eq_true,
          pure_bind, PMF.map, pmf_norm] <;>
        rfl
    | deliverCommit c =>
      by_cases h1c : (1 : Fin 2) ∈ C <;>
        [skip; (cases rs <;>
          [(cases sc <;> rcases fs with _ | ⟨b, ⟨_ | _, rd, od⟩⟩); skip; skip])] <;>
        simp only [g2Step, roCommitSim, h0, h1c, ↓reduceIte, idealRun_backdoor,
          idealRun_ite_backdoor, idealRun_sample, idealRun_pure, ValComState.stepBackdoor,
          ValComState.backdoorView, ValComState.applyDeliverCommit, Bool.false_eq_true,
          PMF.map, pmf_norm, ← apply_ite PMF.pure]
      any_goals rfl
      any_goals refine congrArg (PMF.bind _) (funext fun h => ?_)
      all_goals split_ifs <;> rfl
    | deliverOpen o =>
      by_cases h1c : (1 : Fin 2) ∈ C <;>
        [skip; (cases rs <;>
          [skip; (cases so <;> rcases fs with _ | ⟨b, ⟨_ | _, _ | _, od⟩⟩); skip])] <;>
        simp only [g2Step, roCommitSim, h0, h1c, ↓reduceIte, idealRun_backdoor,
          idealRun_ite_backdoor, idealRun_sample, idealRun_pure, ValComState.stepBackdoor,
          ValComState.backdoorView, ValComState.applyDeliverOpen, Bool.false_eq_true,
          Bool.and_true, Bool.and_false, Bool.and_self, PMF.map, pmf_norm, ← apply_ite PMF.pure]
      any_goals rfl
      any_goals refine congrArg (PMF.bind _) (funext fun r => ?_)
      all_goals split_ifs <;> rfl
  · by_cases hi : i ∈ C <;> uc_norm [g2Step, hi, ↓reduceIte]
  · uc_norm [g2Step]

/-! ### `G₂` simulates `G₁` -/

/-- Map a simulator receiver delivery state to the honest receiver's local state given bit `b`. -/
def simRecToRO (b : Bool) : ROCommitSimRec → ROReceiverState
  | .waiting => .waiting
  | .committed hRec => .committed hRec
  | .opened => .opened b

/-- Waiting simulator receiver state maps to `.waiting`. -/
@[simp, ro_commit_simps]
theorem simRecToRO_waiting (b : Bool) : simRecToRO b .waiting = .waiting := by rw [simRecToRO]

/-- Committed simulator receiver state maps to `.committed hRec`. -/
@[simp, ro_commit_simps]
theorem simRecToRO_committed (b : Bool) (hRec : ℕ) :
    simRecToRO b (.committed hRec) = .committed hRec := by rw [simRecToRO]

/-- Opened simulator receiver state maps to `.opened b`. -/
@[simp, ro_commit_simps]
theorem simRecToRO_opened (b : Bool) : simRecToRO b .opened = .opened b := by rw [simRecToRO]

/-- Probabilistic state relation coupling `G₂` to `G₁`: it samples the digest `h` and the salt
`r` of the honest committer where the simulator has not recorded a digest or an opening yet. -/
@[expose] noncomputable def g2Relate (saltBits outBits : ℕ → ℕ) (κ : ℕ) (s : G2State) :
    PMF HonestState :=
  match s.fcomState with
  | .idle =>
    PMF.pure { cache := s.sim.cache, status := .idle, opened := false, recState := .waiting }
  | .active b phase =>
    match s.sim.simCommit, s.sim.simOpen with
    | none, _ =>
      (dyadicSample saltBits κ).eval.bind fun r =>
        (dyadicSample outBits κ).eval.map fun h =>
          { cache := s.sim.cache, status := .pending b h r,
            opened := phase.opened, recState := simRecToRO b s.sim.recState }
    | some h, none =>
      (dyadicSample saltBits κ).eval.map fun r =>
        { cache := s.sim.cache, status := .pending b h r,
          opened := phase.opened, recState := simRecToRO b s.sim.recState }
    | some h, some o =>
      PMF.pure
        { cache := s.sim.cache, status := .revealed b h o.2 s.badAtReveal,
          opened := phase.opened, recState := simRecToRO b s.sim.recState }

/-- Every state of `G₁` that `g2Relate` gives for an active state of `G₂` has the oracle cache
of the simulator, the `opened` flag of the functionality and the receiver state of the
simulator; only its committer status is sampled. -/
private theorem g2Relate_active {saltBits outBits : ℕ → ℕ} {κ : ℕ} {s : G2State} {b : Bool}
    {ph : CommitmentPhase} (hf : s.fcomState = .active b ph) {hs : HonestState}
    (hhs : hs ∈ (g2Relate saltBits outBits κ s).support) :
    ∃ st, hs = ⟨s.sim.cache, st, ph.opened, simRecToRO b s.sim.recState⟩ := by
  cases hsc : s.sim.simCommit <;> cases hso : s.sim.simOpen <;>
    supp_cases hhs [g2Relate, hf, hsc, hso] <;> exact ⟨_, rfl⟩

/-- Lazy random-oracle memoization in `G₂` commutes with `g2Relate` into a step `f` of `G₁` that
answers by `honestROEval`. -/
private theorem g2Relate_ro_comm {β : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (wrap : ℕ → β) (q : ROCommitQuery) (s : G2State) (f : HonestState → PMF (β × HonestState))
    (hstep : ∀ hs, f hs = (honestROEval false outBits κ q hs).map fun (v, hs') => (wrap v, hs')) :
    ((memoize (fun _ => (dyadicSample outBits κ).eval) q s.sim.cache).map fun (v, cache') =>
        (wrap v, { s with sim := { s.sim with cache := cache' } })).bind
        (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)) =
      (g2Relate saltBits outBits κ s).bind f := by
  obtain rfl : f = _ := funext hstep
  cases hlook : s.sim.cache.lookup q <;> simp only [memoize, hlook] <;>
    (cases hf : s.fcomState <;>
      [skip; (cases hsc : s.sim.simCommit <;> cases hso : s.sim.simOpen)]) <;>
    simp only [g2Relate, honestROEval, *, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      PMF.map, pmf_norm, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind] <;>
    pmf_swap

/-- A step that changes nothing in `G₂` preserves `g2Relate` when `G₁` gives the same answer
and changes nothing in every state that `g2Relate` can give. -/
private theorem g2Relate_pure_noop {β : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (a : β) (s : G2State) (f : HonestState → PMF (β × HonestState))
    (hf : ∀ hs ∈ (g2Relate saltBits outBits κ s).support, f hs = PMF.pure (a, hs)) :
    (PMF.pure (a, s)).bind
        (fun (a', s') => (g2Relate saltBits outBits κ s').map (a', ·)) =
      (g2Relate saltBits outBits κ s).bind f := by
  simp only [PMF.pure_bind, PMF.map]
  exact PMF.bind_congr_on_support _ _ _ fun hs hhs => (hf hs hhs).symm

/-- `G₂` simulates `G₁`: running a program against `g2Step` from the initial state and then
sampling a state of `G₁` from the final state with `g2Relate` has the distribution of running
the program against `honestStep false` from the initial state. -/
theorem g2_simulates_g1 {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp ROExecSpec α) :
    (ProbOracleComp.runWith (g2Step saltBits outBits κ C) prog {}).bind
        (fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)) =
      ProbOracleComp.runWith (honestStep false saltBits outBits κ C) prog {} := by
  refine (ProbOracleComp.runWith_simulation_of_invariant _ _ (g2Relate saltBits outBits κ) G2Inv
    (fun q s hinv _ _ => g2Step_preserves_inv saltBits outBits κ C q s hinv _)
    (fun q s hinv => ?_) prog {} g2Inv_init).trans (PMF.pure_bind _ _)
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · cases hf : s.fcomState with
    | idle =>
      obtain ⟨hsc, hso, hrec⟩ := hinv.idle hf
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
        by_cases h1c : (1 : Fin 2) ∈ C <;>
        simp only [g2Step, g2Relate, honestStep, one_ne_zero, h1c, ↓reduceIte,
          Bool.false_eq_true, hf, hsc, hso, hrec, ro_commit_simps, ValComState.committed,
          pmf_norm]
    | active b₀ ph =>
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · cases x <;> cases hsc : s.sim.simCommit <;> cases hso : s.sim.simOpen <;>
          simp only [g2Step, g2Relate, honestStep, ↓reduceIte, hf, hsc, hso, PMF.map, pmf_norm]
      · rcases hrec : s.sim.recState with _ | hRec | _ <;>
          [have hfl := hinv.waiting hf hrec; have hfl := (hinv.committed hf hrec).2;
            have hfl := hinv.opened hf hrec] <;>
          cases x <;> by_cases h1c : (1 : Fin 2) ∈ C <;>
          simp only [g2Step, one_ne_zero, h1c, hf, hfl, Bool.false_eq_true, ↓reduceIte] <;>
          exact g2Relate_pure_noop _ _ _ _ _ _ fun hs hhs => by
            obtain ⟨st, rfl⟩ := g2Relate_active hf hhs
            simp only [honestStep, one_ne_zero, h1c, hrec, ro_commit_simps, ↓reduceIte]
  · simp only [g2Step]
    exact g2Relate_pure_noop _ _ _ _ _ _ fun hs _ => by simp only [honestStep]
  · cases hf : s.fcomState with
    | idle =>
      obtain ⟨hsc, hso, hrec⟩ := hinv.idle hf
      cases q <;> by_cases h1c : (1 : Fin 2) ∈ C <;>
        simp only [g2Step, g2Relate, honestStep, h1c, hf, hsc, hso, hrec, Bool.false_eq_true,
          ↓reduceIte, PMF.pure_bind, PMF.pure_map]
    | active b₀ ph =>
      cases q
      case readCommit =>
        cases hsc : s.sim.simCommit <;>
          [have hso := hinv.simOpen_none_of_simCommit_none hf hsc; cases hso : s.sim.simOpen] <;>
          simp only [g2Step, g2Relate, honestStep, hf, hsc, hso, PMF.map, pmf_norm]
        pmf_swap
      case' readOpen => cases hop : ph.opened
      case' deliverCommit c | deliverOpen o =>
        cases hrec : s.sim.recState <;> rcases Decidable.em ((1 : Fin 2) ∈ C) with h1c | h1c
      case' deliverOpen.committed.inr => cases hop : ph.opened
      case readOpen.true =>
        rcases hso : s.sim.simOpen with _ | ⟨b', r⟩
        · cases hsc : s.sim.simCommit <;>
            simp only [g2Step, g2Relate, honestStep, hf, hop, hso, hsc, ↓reduceIte, PMF.map,
              pmf_norm]
          pmf_swap
        · obtain ⟨rfl, h, hsc⟩ := hinv.simOpen_some hf hso
          simp only [g2Step, g2Relate, honestStep, hf, hop, hso, hsc, ↓reduceIte, pmf_norm]
      case deliverCommit.waiting.inr =>
        cases hsc : s.sim.simCommit with
        | some h =>
          by_cases hch : c = h <;> cases hso : s.sim.simOpen <;>
            simp only [g2Step, g2Relate, honestStep, h1c, hrec, hsc, hso, hch, hf,
              ro_commit_simps, ↓reduceIte, PMF.map, pmf_norm]
        | none =>
          simp only [g2Step, g2Relate, honestStep, h1c, hrec, hsc, hf, ro_commit_simps, ↓reduceIte,
            PMF.map, pmf_norm]
          pmf_swap with h
          by_cases hch : c = h <;>
            simp only [hch, ↓reduceIte, hinv.simOpen_none_of_simCommit_none hf hsc,
              ro_commit_simps, pmf_norm]
      case deliverOpen.committed.inr.true hRec =>
        obtain ⟨hsc, hrd, -⟩ := hinv.committed hf hrec
        rcases hso : s.sim.simOpen with _ | ⟨b', r'⟩
        · simp only [g2Step, g2Relate, honestStep, h1c, hf, hrec, hsc, hso, hop, hrd,
            ro_commit_simps, Bool.and_self, ↓reduceIte, PMF.map, pmf_norm]
          refine congrArg (PMF.bind _) (funext fun r => ?_)
          by_cases hoo : o = (b₀, r) <;> simp [hoo, hop]
        · obtain ⟨rfl, -⟩ := hinv.simOpen_some hf hso
          by_cases hoo : o = (b', r') <;>
            simp [g2Step, g2Relate, honestStep, h1c, hf, hrec, hsc, hso, hop, hrd, hoo,
              ro_commit_simps]
      -- In all other cases both games answer alike and change nothing.
      all_goals
        simp only [g2Step, *, hinv.simOpen_none hf, Bool.false_eq_true, ↓reduceIte]
        exact g2Relate_pure_noop _ _ _ _ _ _ fun hs hhs => by
          obtain ⟨st, rfl⟩ := g2Relate_active hf hhs
          simp only [honestStep, *, ro_commit_simps, Bool.false_eq_true, ↓reduceIte]
  · by_cases hi : i ∈ C <;> simp only [g2Step, hi, ↓reduceIte]
    · exact g2Relate_ro_comm saltBits outBits κ (fun v => Sum.inr (Sum.inr (Sum.inl (some v)))) q s
        _ fun hs => by simp only [honestStep, hi, ↓reduceIte]
    · exact g2Relate_pure_noop _ _ _ _ _ _ fun hs _ => by simp only [honestStep, hi, ↓reduceIte]
  · simp only [g2Step]
    exact g2Relate_ro_comm saltBits outBits κ (fun v => Sum.inr (Sum.inr (Sum.inr v))) q s _
      fun hs => by simp only [honestStep]

end Cslib.Crypto.Protocols.UC.ROCommitmentInternal

end
