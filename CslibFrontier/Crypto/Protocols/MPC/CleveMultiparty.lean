/-
Copyright (c) 2026 Erik Demaine, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.CleveLowerBound
public import CslibFrontier.Crypto.Protocols.MPC.NoOracle

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multiparty Fail-Stop Coin-Flipping Reduction After Cleve (1986)

This module defines operational fail-stop quit semantics for plain point-to-point `m`-party
protocols (`Cslib.Crypto.Protocols.MPC.Protocol m noOracleSpec`) and formalizes the two-coalition
partition reduction to the two-party approximate-agreement bound in
`CslibFrontier.Crypto.Protocols.MPC.CleveLowerBound` ([Cleve1986], Section 3.2, p. 368).

## Scope and model

Compared to [Cleve1986], this module proves the unconditional multiparty fail-stop reduction with
approximate honest agreement (without `IsPPT` running-time certification; the computational model,
uniform PPT aborting strategies, and asymptotic impossibility theorems are in
`CslibFrontier.Crypto.Protocols.MPC.CleveComputational`).
`Schedule m noOracleSpec` serializes communication into sequential point-to-point rounds (yielding
denominator `2 * sc.length + 1`), whereas [Cleve1986] (Sections 3.1–3.2, pp. 367–368) counts `r`
simultaneous rounds over `c` subset-shared channels among `s` parties (serializing to `r * s * c`
messages and denominator `4 * r * s * c + 1`). Given canonical quit messages `q : QuitMsgs sc`,
coalition `corrupt` quits from round `k` by sending `qMsg` in every round `j ≥ k` with
`corrupt sender = true` (`stepsExecQuit`). Its causal default output `stepsLocalDefaultOut`
simulates remaining rounds against a quitting complement using only `corrupt`'s local states.
Interactive conditional abort (`stepsExecCondAbort`) compares that bit to `trigger` and either quits
at round `k` or delivers message `k` and quits at `k + 1`.

Partitioning `Fin m` via `side : Fin m → Fin 2` with representatives `rep₀`, `rep₁` reduces
directly on `proto.sampleCoins` to `TwoPartyCoinFlip sc.length` (no `PrefixBackup`, no self-message
guard, no `[Finite]` coins). The balanced partition `halfSide m` gives coalitions of size
`≤ ⌈m / 2⌉` (`mpc_cleve_half_corrupt_bias`) and exact size `t` for `m = 2 * t`
(`mpc_cleve_two_t_bias`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.QuitMsgs`: quit message per round of `sc`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.stepsExecQuit`, `.stepsLocalDefaultOut`,
  `.stepsExecCondAbort`: quit, causal default-output, and conditional-abort execution on `Steps`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.protocolOutQuit`, `.protocolOutFailStop`: party
  outputs under quit and fail-stop runs.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.AbortStrategy.corruptCoalition`, `.honestRep`,
  `halfSide`: partition coalition, honest representative, and balanced `(⌈m/2⌉, ⌊m/2⌋)` split.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.CoalitionCoins`, `.coalitionSample`, `.mergeCoins`:
  independent per-coalition sampling of a `Fin m`-indexed family and its recombination.

## Main results

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.stepsExecQuit_ge_length`,
  `.protocolOutQuit_length`, `.protocolOutFailStop_eq`: equivalence of quitting at or after
  `sc.length` (`sc.length ≤ quitFrom`, specialized at `sc.length` in `protocolOutQuit_length`)
  to honest execution and of operational fail-stop to pre- and post-round quit outputs.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.mpc_cleve_partition_bias`,
  `.mpc_cleve_partition_half_bias`: approximate-agreement bias bounds for any partition `side`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.mpc_cleve_half_corrupt_bias`,
  `.mpc_cleve_two_t_bias`: `⌈m / 2⌉`-corruption (`m ≥ 2`) and `n = 2 * t` (`t`-corruption) bounds.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.eval_pi_eq_coalition_bind`,
  `.card_halfSide_filter`, `.card_corruptCoalition_halfSide_le`: two-coalition factorization of
  `OracleComp.pi` and coalition sizes of `halfSide m`.

## References

* [R. Cleve, *Limits on the Security of Coin Flips when Half the Processors Are Faulty*][Cleve1986],
  Sections 2.2 and 3.1–3.2, pp. 365–368.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.CleveLowerBound

open Cslib.Crypto.Protocols.MPC Cslib.Probability.PMF

/-! ### Operational fail-stop quit semantics on `MPC.Steps` -/

/-- Canonical default ("quit") messages sent in each round of a plain point-to-point schedule
`sc : Schedule m noOracleSpec` once a faulty sender has quit. -/
@[expose] def QuitMsgs {m : ℕ} : Schedule m noOracleSpec → Type
  | [] => Unit
  | .message _ _ Msg :: sc => Msg × QuitMsgs sc
  | .oracle op _ :: _ => op.elim

/-- Execute `steps` deterministically when every party with `corrupt s = true` quits starting from
round `quitFrom` (replacing its outgoing message by `qMsg` for all rounds `≥ quitFrom`) while all
other parties run honestly. -/
@[expose] def stepsExecQuit {m : ℕ} {State Out : Fin m → Type} {sc : Schedule m noOracleSpec}
    (q : QuitMsgs sc) (corrupt : Fin m → Bool) (quitFrom : ℕ)
    (steps : Steps State Out sc) (st : (i : Fin m) → State i) : (i : Fin m) → sc.Received i :=
  match steps, q with
  | .done _, () => fun _ => ()
  | .message (sender := s) send next, (qMsg, qRest) =>
    let msg := if quitFrom = 0 ∧ corrupt s = true then qMsg else send (st s)
    let r := Round.deliverMessage (spec := noOracleSpec) msg
    fun i => (r i, stepsExecQuit qRest corrupt (quitFrom - 1) next (fun j => (st j, r j)) i)
  | .oracle (op := op) .., _ => op.elim

/-- Causal local simulation of party `rep`'s default output if the complementary coalition
(`honest s = false`) quits immediately: reads **only** the local states `stH` of parties with
`honest i = true`. -/
@[expose] def stepsLocalDefaultOut {m : ℕ} {State Out : Fin m → Type}
    {sc : Schedule m noOracleSpec} (q : QuitMsgs sc) (honest : Fin m → Bool)
    (steps : Steps State Out sc)
    (stH : (i : Fin m) → honest i = true → State i)
    (rep : Fin m) (hrep : honest rep = true) : Out rep :=
  match steps, q with
  | .done output, () => output rep (stH rep hrep)
  | .message (sender := s) send next, (qMsg, qRest) =>
    let msg := if hs : honest s = true then send (stH s hs) else qMsg
    let r := Round.deliverMessage (spec := noOracleSpec) msg
    stepsLocalDefaultOut qRest honest next (fun j hj => (stH j hj, r j)) rep hrep
  | .oracle (op := op) .., _ => op.elim

/-- Interactive fail-stop execution of Cleve's conditional-abort strategy at round `t`: runs
honestly for rounds `< t`, lets coalition `corrupt` locally evaluate its representative `repC`'s
default output via `stepsLocalDefaultOut` from `corrupt`'s own states, and quits from round `t` if
that bit equals `trigger` or delivers message `t` honestly and quits from round `t + 1` otherwise.
-/
@[expose] def stepsExecCondAbort {m : ℕ} {State Out : Fin m → Type}
    {sc : Schedule m noOracleSpec} (q : QuitMsgs sc) (corrupt : Fin m → Bool)
    (repC : Fin m) (hrepC : corrupt repC = true) [DecidableEq (Out repC)]
    (t : ℕ) (trigger : Out repC)
    (steps : Steps State Out sc) (st : (i : Fin m) → State i) :
    (i : Fin m) → sc.Received i :=
  match steps with
  | .done _ => fun _ => ()
  | .message (sender := s) send next =>
    match t with
    | 0 =>
      let dec := stepsLocalDefaultOut q corrupt (.message send next) (fun j _ => st j) repC hrepC
      if dec = trigger then
        stepsExecQuit q corrupt 0 (.message send next) st
      else
        let r := Round.deliverMessage (spec := noOracleSpec) (send (st s))
        fun i => (r i, stepsExecQuit q.2 corrupt 0 next (fun j => (st j, r j)) i)
    | k + 1 =>
      let r := Round.deliverMessage (spec := noOracleSpec) (send (st s))
      fun i =>
        (r i, stepsExecCondAbort q.2 corrupt repC hrepC k trigger next (fun j => (st j, r j)) i)
  | .oracle (op := op) .. => op.elim

/-- Quitting at or after `sc.length` coincides with honest deterministic transcript execution. -/
theorem stepsExecQuit_ge_length {m : ℕ} {State Out : Fin m → Type}
    {sc : Schedule m noOracleSpec} {steps : Steps State Out sc} {q : QuitMsgs sc}
    {corrupt : Fin m → Bool} {quitFrom : ℕ} {st : (i : Fin m) → State i}
    (hge : sc.length ≤ quitFrom) :
    stepsExecQuit q corrupt quitFrom steps st = stepsExecDet steps st :=
  match sc, steps, q, corrupt, quitFrom, st, hge with
  | _, .done _, (), _, _, _, _ => rfl
  | _ :: scRest, .message send next, (qMsg, qRest), corrupt, quitFrom, st, hge => by
    simp only [List.length_cons] at hge
    have hne : quitFrom ≠ 0 := by omega
    have hge' : scRest.length ≤ quitFrom - 1 := by omega
    simp only [stepsExecQuit, stepsExecDet, hne, false_and, ↓reduceIte]
    funext i
    exact congrArg (_, ·) (congrFun (stepsExecQuit_ge_length hge') i)
  | _, .oracle (op := op) .., _, _, _, _, _ => op.elim

private theorem outputAt_stepsExecQuit_zero {m : ℕ} {State Out : Fin m → Type} :
    ∀ {sc : Schedule m noOracleSpec} (steps : Steps State Out sc) (q : QuitMsgs sc)
      (honest : Fin m → Bool) (st : (i : Fin m) → State i)
      (rep : Fin m) (hrep : honest rep = true),
      steps.outputAt rep (st rep) (stepsExecQuit q (fun i => !honest i) 0 steps st rep) =
        stepsLocalDefaultOut q honest steps (fun j _ => st j) rep hrep
  | _, .done _, (), _, _, _, _ => rfl
  | _, .message (sender := s) send next, (qMsg, qRest), honest, st, rep, hrep => by
    cases hs : honest s
    · simp only [stepsExecQuit, stepsLocalDefaultOut, Steps.outputAt, hs, Bool.not_false,
        and_true, ↓reduceIte, Bool.false_eq_true, ↓reduceDIte, Nat.zero_sub]
      exact outputAt_stepsExecQuit_zero next qRest honest
        (fun j => (st j, Round.deliverMessage (spec := noOracleSpec) qMsg j)) rep hrep
    · simp only [stepsExecQuit, stepsLocalDefaultOut, Steps.outputAt, hs, Bool.not_true,
        Bool.false_eq_true, and_false, ↓reduceIte, ↓reduceDIte, Nat.zero_sub]
      exact outputAt_stepsExecQuit_zero next qRest honest
        (fun j => (st j, Round.deliverMessage (spec := noOracleSpec) (send (st s)) j)) rep hrep
  | _, .oracle (op := op) .., _, _, _, _, _ => op.elim

private theorem stepsExecQuit_succ_of_honest_sender {m : ℕ} {State Out : Fin m → Type} :
    ∀ {sc : Schedule m noOracleSpec} (steps : Steps State Out sc) (q : QuitMsgs sc)
      (corrupt : Fin m → Bool) (t : Fin sc.length),
      corrupt (roundSender (sc.get t)) = false →
      ∀ (st : (i : Fin m) → State i),
        stepsExecQuit q corrupt (t.val + 1) steps st =
          stepsExecQuit q corrupt t.val steps st
  | _, .done _, _, _, t, _, _ => t.elim0
  | _, .message (sender := s) send next, (qMsg, qRest), corrupt, t, hround, st => by
    cases t using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, List.get_eq_getElem, List.getElem_cons_zero, roundSender] at hround
      simp only [stepsExecQuit, Fin.val_zero, Nat.zero_add, one_ne_zero, ↓reduceIte,
        hround, Bool.false_eq_true, and_false, Nat.sub_self, Nat.zero_sub]
    | succ k =>
      simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at hround
      simp only [stepsExecQuit, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        false_and, ↓reduceIte, Nat.add_sub_cancel]
      funext i
      exact congrArg (_, ·)
        (congrFun (stepsExecQuit_succ_of_honest_sender next qRest corrupt k hround _) i)
  | _, .oracle (op := op) .., _, _, _, _, _ => op.elim

private theorem outputAt_stepsExecCondAbort {m : ℕ} {State Out : Fin m → Type} :
    ∀ {sc : Schedule m noOracleSpec} (steps : Steps State Out sc) (q : QuitMsgs sc)
      (corrupt : Fin m → Bool) (repC : Fin m) (hrepC : corrupt repC = true)
      [DecidableEq (Out repC)] (t : ℕ) (trigger : Out repC)
      (st : (i : Fin m) → State i) (repH : Fin m),
      steps.outputAt repH (st repH)
          (stepsExecCondAbort q corrupt repC hrepC t trigger steps st repH) =
        if steps.outputAt repC (st repC)
            (stepsExecQuit q (fun i => !corrupt i) t steps st repC) = trigger then
          steps.outputAt repH (st repH) (stepsExecQuit q corrupt t steps st repH)
        else
          steps.outputAt repH (st repH) (stepsExecQuit q corrupt (t + 1) steps st repH)
  | _, .done _, (), _, _, _, _, _, _, _, _ => by
    split_ifs <;> rfl
  | _, .message send next, (qMsg, qRest), corrupt, repC, hrepC, _, 0, trigger, st, repH => by
    simp only [stepsExecCondAbort]
    rw [← outputAt_stepsExecQuit_zero (.message send next) (qMsg, qRest) corrupt st repC hrepC]
    split_ifs
    · rfl
    · simp only [stepsExecQuit, Steps.outputAt, Nat.zero_add, one_ne_zero, false_and, ↓reduceIte,
        Nat.sub_self]
  | _, .message (sender := s) send next, (qMsg, qRest), corrupt, repC, hrepC, _, k + 1, trigger,
      st, repH => by
    simp only [stepsExecCondAbort, stepsExecQuit, Steps.outputAt, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, false_and, ↓reduceIte, Nat.add_sub_cancel]
    exact outputAt_stepsExecCondAbort next qRest corrupt repC hrepC k trigger
      (fun j => (st j, Round.deliverMessage (spec := noOracleSpec) (send (st s)) j)) repH
  | _, .oracle (op := op) .., _, _, _, _, _, _, _, _, _ => op.elim

/-! ### Protocol-level quit and fail-stop outputs -/

/-- Party `i`'s output in `proto` when coalition `corrupt` quits starting from round `quitFrom`
on coin profile `coins`. -/
@[expose] def protocolOutQuit {m : ℕ} {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (corrupt : Fin m → Bool) (quitFrom : ℕ)
    (coins : (i : Fin m) → Coins i) (i : Fin m) : Bool :=
  proto.steps.outputAt i ((), coins i)
    (stepsExecQuit q corrupt quitFrom proto.steps (fun j => ((), coins j)) i)

/-- Quitting at `sc.length` coincides with honest deterministic execution `protocolOutDet`. -/
theorem protocolOutQuit_length {m : ℕ} {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (corrupt : Fin m → Bool) (coins : (i : Fin m) → Coins i) (i : Fin m) :
    protocolOutQuit proto q corrupt sc.length coins i =
      protocolOutDet proto (fun _ => ()) coins i := by
  simp only [protocolOutQuit, protocolOutDet, Protocol.outputOfView, protocolViewDet,
    stepsExecQuit_ge_length le_rfl]

/-- Corrupted coalition `Finset (Fin m)` for strategy `strat` under two-coalition partition
`side : Fin m → Fin 2`. -/
@[expose] def AbortStrategy.corruptCoalition {m : ℕ} {sc : Schedule m noOracleSpec}
    (side : Fin m → Fin 2) : AbortStrategy sc.length → Finset (Fin m)
  | .abortInitial c => Finset.univ.filter fun i => side i = c
  | .condAbort t _ => Finset.univ.filter fun i => side i = side (roundSender (sc.get t))

/-- Honest representative targeted by strategy `strat` under partition `side` with representatives
`rep₀` (`side rep₀ = 0`) and `rep₁` (`side rep₁ = 1`). -/
@[expose] def AbortStrategy.honestRep {m : ℕ} {sc : Schedule m noOracleSpec}
    (side : Fin m → Fin 2) (rep₀ rep₁ : Fin m) : AbortStrategy sc.length → Fin m
  | .abortInitial 0 => rep₁
  | .abortInitial 1 => rep₀
  | .condAbort t _ => if side (roundSender (sc.get t)) = 0 then rep₁ else rep₀

/-- The designated honest representative never belongs to the corrupted coalition. -/
theorem AbortStrategy.honestRep_notMem_corruptCoalition {m : ℕ} {sc : Schedule m noOracleSpec}
    (side : Fin m → Fin 2) {rep₀ rep₁ : Fin m} (hrep₀ : side rep₀ = 0) (hrep₁ : side rep₁ = 1)
    (strat : AbortStrategy sc.length) :
    strat.honestRep side rep₀ rep₁ ∉ strat.corruptCoalition side := by
  cases strat with
  | abortInitial c =>
    fin_cases c <;> simp [corruptCoalition, honestRep, hrep₀, hrep₁]
  | condAbort t _ =>
    by_cases hs : side (roundSender (sc.get t)) = 0
    · simp only [corruptCoalition, honestRep, hs, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and, hrep₁]
      decide
    · have hs1 : side (roundSender (sc.get t)) = 1 := by omega
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [corruptCoalition, honestRep, hs1, h10, ↓reduceIte, Finset.mem_filter,
        Finset.mem_univ, true_and, hrep₀]
      decide

/-- Output bit of the honest representative under interactive fail-stop execution of `strat` for
the two-coalition partition `side` with representatives `rep₀` (`side rep₀ = 0`) and `rep₁`
(`side rep₁ = 1`). -/
@[expose] def protocolOutFailStop {m : ℕ} {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1)
    (strat : AbortStrategy sc.length) (coins : (i : Fin m) → Coins i) : Bool :=
  match strat with
  | .abortInitial 0 => protocolOutQuit proto q (fun i => side i == 0) 0 coins rep₁
  | .abortInitial 1 => protocolOutQuit proto q (fun i => side i == 1) 0 coins rep₀
  | .condAbort t trigger =>
    if side (roundSender (sc.get t)) = 0 then
      proto.steps.outputAt rep₁ ((), coins rep₁)
        (stepsExecCondAbort q (fun i => side i == 0) rep₀ (by simp [hrep₀])
          t.val trigger proto.steps (fun j => ((), coins j)) rep₁)
    else
      proto.steps.outputAt rep₀ ((), coins rep₀)
        (stepsExecCondAbort q (fun i => side i == 1) rep₁ (by simp [hrep₁])
          t.val trigger proto.steps (fun j => ((), coins j)) rep₀)

private theorem not_beq_fin2 {m : ℕ} (side : Fin m → Fin 2) {c c' : Fin 2} (h : c ≠ c') :
    (fun i => !(side i == c)) = fun i => side i == c' := by
  funext i
  generalize side i = x
  fin_cases c <;> fin_cases c' <;> fin_cases x <;> simp_all

/-- Exact operational equivalence between interactive conditional-abort execution
`protocolOutFailStop` and Cleve's pre- and post-round quit-output selection rule. -/
theorem protocolOutFailStop_eq {m : ℕ} {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1)
    (t : Fin sc.length) (trigger : Bool) (coins : (i : Fin m) → Coins i) :
    protocolOutFailStop proto q side rep₀ hrep₀ rep₁ hrep₁ (.condAbort t trigger) coins =
      if side (roundSender (sc.get t)) = 0 then
        if protocolOutQuit proto q (fun i => side i == 1) t.val coins rep₀ = trigger then
          protocolOutQuit proto q (fun i => side i == 0) t.val coins rep₁
        else
          protocolOutQuit proto q (fun i => side i == 0) (t.val + 1) coins rep₁
      else
        if protocolOutQuit proto q (fun i => side i == 0) t.val coins rep₁ = trigger then
          protocolOutQuit proto q (fun i => side i == 1) t.val coins rep₀
        else
          protocolOutQuit proto q (fun i => side i == 1) (t.val + 1) coins rep₀ := by
  by_cases hs : side (roundSender (sc.get t)) = 0
  · simp only [protocolOutFailStop, hs, ↓reduceIte]
    rw [outputAt_stepsExecCondAbort (st := fun j => ((), coins j)),
      not_beq_fin2 side (c' := 1) (by decide)]
    rfl
  · simp only [protocolOutFailStop, hs, ↓reduceIte]
    rw [outputAt_stepsExecCondAbort (st := fun j => ((), coins j)),
      not_beq_fin2 side (c' := 0) (by decide)]
    rfl

/-! ### Independent coalition coin factorization -/

/-- Values of a `Fin m`-indexed family restricted to coalition `b` of partition `side`. -/
abbrev CoalitionCoins {m : ℕ} (Coins : Fin m → Type) (side : Fin m → Fin 2) (b : Fin 2) : Type :=
  (i : Fin m) → side i = b → Coins i

/-- Recombine the coalition-`0` and coalition-`1` restrictions into a full `Fin m`-indexed
family. -/
@[expose] def mergeCoins {m : ℕ} {Coins : Fin m → Type} (side : Fin m → Fin 2)
    (pair : CoalitionCoins Coins side 0 × CoalitionCoins Coins side 1) (i : Fin m) : Coins i :=
  if h : side i = 0 then pair.1 i h else pair.2 i (by omega)

/-- Independently run the coordinates of `samp` belonging to coalition `b` of partition `side`. -/
@[expose] def coalitionSample {m : ℕ} {Coins : Fin m → Type}
    (samp : (i : Fin m) → ProbComp (Coins i)) (side : Fin m → Fin 2) (b : Fin 2) :
    ProbComp (CoalitionCoins Coins side b) :=
  OracleComp.pi fun i =>
    if h : side i = b then (fun c _ => c) <$> samp i else pure fun hb => (h hb).elim

/-- Independently sampling all `m` coordinates equals independently sampling the two coalitions of
`side` and recombining them with `mergeCoins`. -/
theorem eval_pi_eq_coalition_bind :
    ∀ {m : ℕ} {Coins : Fin m → Type} (samp : (i : Fin m) → ProbComp (Coins i))
      (side : Fin m → Fin 2),
      ProbComp.eval (OracleComp.pi samp) =
        ((ProbComp.eval (coalitionSample samp side 0)).bind fun c₀ =>
          (ProbComp.eval (coalitionSample samp side 1)).map (c₀, ·)).map (mergeCoins side)
  | 0, _, _, _ => by
    simp only [coalitionSample, OracleComp.pi_zero, ProbComp.eval_pure, PMF.pure_bind,
      PMF.pure_map]
    exact congrArg PMF.pure (funext fun (i : Fin 0) => i.elim0)
  | k + 1, Coins, samp, side => by
    have ih := eval_pi_eq_coalition_bind (fun j : Fin k => samp j.succ) (fun j => side j.succ)
    simp only [coalitionSample] at ih
    have hside0 : side 0 = 0 ∨ side 0 = 1 := by omega
    rcases hside0 with hs0 | hs0
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [OracleComp.pi_succ, coalitionSample, hs0, h01, ↓reduceDIte]
      rw [ProbComp.eval_bind]
      simp_rw [ProbComp.eval_map]
      rw [ih]
      pmf_swap with a c₀ c₁
      refine congrArg PMF.pure (funext fun i => ?_)
      cases i using Fin.cases with
      | zero => simp [mergeCoins, hs0]
      | succ j => simp [mergeCoins]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [OracleComp.pi_succ, coalitionSample, hs0, h10, ↓reduceDIte]
      rw [ProbComp.eval_bind]
      simp_rw [ProbComp.eval_map]
      rw [ih]
      pmf_swap with c₀ a c₁
      refine congrArg PMF.pure (funext fun i => ?_)
      cases i using Fin.cases with
      | zero => simp [mergeCoins, hs0, h10]
      | succ j => simp [mergeCoins]

/-! ### Partition reduction to `TwoPartyCoinFlip sc.length` -/

private noncomputable def twoPartyCoinFlipOfPartition {m : ℕ} {sc : Schedule m noOracleSpec}
    {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) :
    TwoPartyCoinFlip sc.length :=
  TwoPartyCoinFlip.ofProbComp
    (coalitionSample proto.sampleCoins side 0)
    (coalitionSample proto.sampleCoins side 1)
    (fun t => side (roundSender (sc.get t)))
    (fun t pair => protocolOutQuit proto q (fun i => side i == 1) t.val (mergeCoins side pair) rep₀)
    (fun t pair => protocolOutQuit proto q (fun i => side i == 0) t.val (mergeCoins side pair) rep₁)
    ⟨fun c₀ =>
      stepsLocalDefaultOut q (fun i => side i == 0) proto.steps
        (fun j hj => ((), c₀ j (by simpa using hj))) rep₀ (by simp [hrep₀]),
      fun c₀ c₁ => by
        simp only [Fin.val_zero, protocolOutQuit]
        rw [← not_beq_fin2 side (c := 0) (by decide),
          outputAt_stepsExecQuit_zero proto.steps q (fun i => side i == 0)
            (fun j => ((), mergeCoins side (c₀, c₁) j)) rep₀ (by simp [hrep₀])]
        congr 1
        funext j hj
        have hj0 : side j = 0 := by simpa using hj
        simp [mergeCoins, hj0]⟩
    ⟨fun c₁ =>
      stepsLocalDefaultOut q (fun i => side i == 1) proto.steps
        (fun j hj => ((), c₁ j (by simpa using hj))) rep₁ (by simp [hrep₁]),
      fun c₀ c₁ => by
        simp only [Fin.val_zero, protocolOutQuit]
        rw [← not_beq_fin2 side (c := 1) (by decide),
          outputAt_stepsExecQuit_zero proto.steps q (fun i => side i == 1)
            (fun j => ((), mergeCoins side (c₀, c₁) j)) rep₁ (by simp [hrep₁])]
        congr 1
        funext j hj
        have hj1 : side j = 1 := by simpa using hj
        have hj0 : side j ≠ 0 := by omega
        simp [mergeCoins, hj0]⟩
    (fun t hs pair => by
      simp only [protocolOutQuit, Fin.val_succ, Fin.val_castSucc]
      rw [stepsExecQuit_succ_of_honest_sender proto.steps q (fun i => side i == 1) t (hs ▸ rfl)])
    (fun t hs pair => by
      simp only [protocolOutQuit, Fin.val_succ, Fin.val_castSucc]
      rw [stepsExecQuit_succ_of_honest_sender proto.steps q (fun i => side i == 0) t (hs ▸ rfl)])

private theorem disagreeProb_twoPartyCoinFlipOfPartition {m : ℕ} {sc : Schedule m noOracleSpec}
    {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) :
    (twoPartyCoinFlipOfPartition proto q side rep₀ hrep₀ rep₁ hrep₁).disagreeProb =
      (((proto.evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 rep₀ ≠ res.2 rep₁)) true).toReal := by
  rw [twoPartyCoinFlipOfPartition, TwoPartyCoinFlip.disagreeProb_ofProbComp,
    protocol_evalWith_noOracle_eq, eval_pi_eq_coalition_bind proto.sampleCoins side,
    PMF.map_comp, PMF.map_comp]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) ?_
  refine congrArg (fun f => PMF.map f _) (funext fun pair => ?_)
  simp only [Fin.val_last, Function.comp_def, protocolOutQuit_length]

private theorem abortProb_twoPartyCoinFlipOfPartition {m : ℕ} {sc : Schedule m noOracleSpec}
    {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1)
    (strat : AbortStrategy sc.length) :
    (twoPartyCoinFlipOfPartition proto q side rep₀ hrep₀ rep₁ hrep₁).abortProb strat =
      (((ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
        fun coins => protocolOutFailStop proto q side rep₀ hrep₀ rep₁ hrep₁ strat coins)
          true).toReal := by
  rw [twoPartyCoinFlipOfPartition, TwoPartyCoinFlip.abortProb_ofProbComp,
    eval_pi_eq_coalition_bind proto.sampleCoins side, PMF.map_comp]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) ?_
  refine congrArg (fun f => PMF.map f _) (funext fun pair => ?_)
  cases strat with
  | abortInitial corrupt =>
    match corrupt with
    | 0 => rfl
    | 1 => rfl
  | condAbort t trigger =>
    simpa only [Function.comp_def, Fin.val_castSucc, Fin.val_succ] using
      (protocolOutFailStop_eq proto q side rep₀ hrep₀ rep₁ hrep₁ t trigger
        (mergeCoins side pair)).symm

/-! ### Multiparty fail-stop bias lower bounds (`⌈m / 2⌉` and `n = 2t`) -/

/-- General two-coalition partition fail-stop bias lower bound relative to any reference
probability `p : ℝ` (unconditional step after [Cleve1986], Section 3.2, p. 368): some strategy
`strat : AbortStrategy sc.length` corrupting one side of `side` shifts the opposite representative's
interactive fail-stop output probability away from `p` by at least
`(1 - 2 * δ - |2 * p - 1|) / (4 * sc.length + 2)`, where `δ = Pr[out_{rep₀} ≠ out_{rep₁}]`. -/
theorem mpc_cleve_partition_bias {m : ℕ} {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) (p : ℝ) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let δ := ((eval.map fun res => decide (res.2 rep₀ ≠ res.2 rep₁)) true).toReal
    ∃ strat : AbortStrategy sc.length,
      (1 - 2 * δ - |2 * p - 1|) / (4 * sc.length + 2 : ℝ) ≤
        |(((ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
          fun coins => protocolOutFailStop proto q side rep₀ hrep₀ rep₁ hrep₁ strat coins)
            true).toReal - p| := by
  dsimp only
  rcases cleve_exists_biasing_abort
    (twoPartyCoinFlipOfPartition proto q side rep₀ hrep₀ rep₁ hrep₁) p with ⟨strat, hstrat⟩
  refine ⟨strat, ?_⟩
  rwa [disagreeProb_twoPartyCoinFlipOfPartition, abortProb_twoPartyCoinFlipOfPartition] at hstrat

/-- General two-coalition partition bias-from-`1/2` lower bound matching the `ε`-consistent setting
of [Cleve1986] (Section 3.2, p. 368; unconditional step without `IsPPT` certification): some
`strat : AbortStrategy sc.length` shifts the honest representative's interactive fail-stop output
probability away from `1 / 2` by at least `(agree - 1 / 2) / (2 * sc.length + 1)`, where
`agree = Pr[out_{rep₀} = out_{rep₁}]`. -/
theorem mpc_cleve_partition_half_bias {m : ℕ} {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let agree := ((eval.map fun res => decide (res.2 rep₀ = res.2 rep₁)) true).toReal
    ∃ strat : AbortStrategy sc.length,
      (agree - 1 / 2) / (2 * sc.length + 1 : ℝ) ≤
        |(((ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
          fun coins => protocolOutFailStop proto q side rep₀ hrep₀ rep₁ hrep₁ strat coins)
            true).toReal - 1 / 2| := by
  dsimp only
  let P := twoPartyCoinFlipOfPartition proto q side rep₀ hrep₀ rep₁ hrep₁
  rcases cleve_exists_half_biasing_abort P with ⟨strat, hstrat⟩
  refine ⟨strat, ?_⟩
  rw [abortProb_twoPartyCoinFlipOfPartition, disagreeProb_twoPartyCoinFlipOfPartition] at hstrat
  simp only [ne_eq, decide_not, map_not_true] at hstrat
  ennreal_to_real at hstrat
  convert hstrat using 2
  linarith

/-- Balanced two-coalition partition of `Fin m` into `⌈m / 2⌉ = (m + 1) / 2` parties (side `0`)
and `⌊m / 2⌋ = m / 2` parties (side `1`). -/
@[expose] def halfSide (m : ℕ) (i : Fin m) : Fin 2 :=
  if i.val < (m + 1) / 2 then 0 else 1

/-- Coalition sizes of the balanced partition `halfSide m`: `(m + 1) / 2` on side `0` and
`m - (m + 1) / 2` on side `1`. -/
theorem card_halfSide_filter (m : ℕ) (c : Fin 2) :
    (Finset.univ.filter fun i : Fin m => halfSide m i = c).card =
      if c = 0 then (m + 1) / 2 else m - (m + 1) / 2 := by
  fin_cases c
  · have heq : (Finset.univ.filter fun i : Fin m => halfSide m i = 0) =
        Finset.univ.filter fun i : Fin m => (i : ℕ) < (m + 1) / 2 := by
      ext i
      simp [halfSide]
    simpa [heq] using Fin.card_filter_val_lt_of_le (n := m) (m := (m + 1) / 2) (by omega)
  · have heq : (Finset.univ.filter fun i : Fin m => halfSide m i = 1) =
        Finset.univ.filter fun i : Fin m => (m + 1) / 2 ≤ (i : ℕ) := by
      ext i
      simp [halfSide, not_lt]
    simpa [heq] using Cslib.ForMathlib.Fin.card_filter_le_val (n := m) ((m + 1) / 2)

/-- Any fail-stop abort strategy under `halfSide m` corrupts at most `(m + 1) / 2` parties. -/
theorem card_corruptCoalition_halfSide_le {m : ℕ} {sc : Schedule m noOracleSpec}
    (strat : AbortStrategy sc.length) :
    (strat.corruptCoalition (halfSide m)).card ≤ (m + 1) / 2 := by
  cases strat <;>
    rw [AbortStrategy.corruptCoalition, card_halfSide_filter] <;> split_ifs <;> omega

private theorem card_corruptCoalition_halfSide_two_mul {t : ℕ}
    {sc : Schedule (2 * t) noOracleSpec} (strat : AbortStrategy sc.length) :
    (strat.corruptCoalition (halfSide (2 * t))).card = t := by
  cases strat <;>
    rw [AbortStrategy.corruptCoalition, card_halfSide_filter] <;> split_ifs <;> omega

/-- Multiparty `⌈m / 2⌉`-corruption fail-stop bias lower bound for every `m ≥ 2` after
[Cleve1986] (Section 3.2, p. 368; unconditional step without `IsPPT` certification): partitioning
`Fin m` by `halfSide m` yields an explicit fail-stop strategy `strat` whose corrupted coalition has
size at most `(m + 1) / 2`, leaves its honest representative `h` outside the coalition, and biases
`h`'s output from `1 / 2` by at least `(agree - 1 / 2) / (2 * sc.length + 1)`. -/
theorem mpc_cleve_half_corrupt_bias {m : ℕ} (hm : 2 ≤ m) {sc : Schedule m noOracleSpec}
    {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) :
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let hrep₀ : halfSide m rep₀ = 0 := by
      simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]
      omega
    let hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let agree := ((eval.map fun res => decide (res.2 rep₀ = res.2 rep₁)) true).toReal
    ∃ strat : AbortStrategy sc.length,
      (strat.corruptCoalition (halfSide m)).card ≤ (m + 1) / 2 ∧
        strat.honestRep (halfSide m) rep₀ rep₁ ∉ strat.corruptCoalition (halfSide m) ∧
        (agree - 1 / 2) / (2 * sc.length + 1 : ℝ) ≤
          |(((ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
            fun coins =>
              protocolOutFailStop proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat coins)
              true).toReal - 1 / 2| := by
  intro rep₀ rep₁ hrep₀ hrep₁ eval agree
  rcases mpc_cleve_partition_half_bias proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ with
    ⟨strat, hbias⟩
  exact ⟨strat, card_corruptCoalition_halfSide_le strat,
    strat.honestRep_notMem_corruptCoalition (halfSide m) hrep₀ hrep₁, hbias⟩

/-- Multiparty `n = 2 * t` fail-stop bias lower bound with exactly `t` corrupted parties (`1 ≤ t`)
after [Cleve1986] (Section 3.2, p. 368; unconditional step without `IsPPT` certification):
partitioning `Fin (2 * t)` into two coalitions of exact size `t` via `halfSide (2 * t)` yields an
explicit fail-stop strategy `strat` whose corrupted coalition has exact cardinality `t`, leaves its
honest representative outside the coalition, and biases that representative's output from `1 / 2`
by at least `(agree - 1 / 2) / (2 * sc.length + 1)`. -/
theorem mpc_cleve_two_t_bias {t : ℕ} (ht : 1 ≤ t) {sc : Schedule (2 * t) noOracleSpec}
    {Coins : Fin (2 * t) → Type}
    (proto : Protocol (2 * t) noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) :
    let rep₀ : Fin (2 * t) := ⟨0, by omega⟩
    let rep₁ : Fin (2 * t) := ⟨t, by omega⟩
    let hrep₀ : halfSide (2 * t) rep₀ = 0 := by
      simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]
      omega
    let hrep₁ : halfSide (2 * t) rep₁ = 1 := by
      simp only [halfSide, rep₁, ite_eq_right_iff]
      omega
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let agree := ((eval.map fun res => decide (res.2 rep₀ = res.2 rep₁)) true).toReal
    ∃ strat : AbortStrategy sc.length,
      (strat.corruptCoalition (halfSide (2 * t))).card = t ∧
        strat.honestRep (halfSide (2 * t)) rep₀ rep₁ ∉
          strat.corruptCoalition (halfSide (2 * t)) ∧
        (agree - 1 / 2) / (2 * sc.length + 1 : ℝ) ≤
          |(((ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
            fun coins =>
              protocolOutFailStop proto q (halfSide (2 * t)) rep₀ hrep₀ rep₁ hrep₁ strat coins)
              true).toReal - 1 / 2| := by
  intro rep₀ rep₁ hrep₀ hrep₁ eval agree
  rcases mpc_cleve_partition_half_bias proto q (halfSide (2 * t)) rep₀ hrep₀ rep₁ hrep₁ with
    ⟨strat, hbias⟩
  exact ⟨strat, card_corruptCoalition_halfSide_two_mul strat,
    strat.honestRep_notMem_corruptCoalition (halfSide (2 * t)) hrep₀ hrep₁, hbias⟩

end Cslib.Crypto.Protocols.MPC.CleveLowerBound
