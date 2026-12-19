/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Malicious

/-!
# Idealized `(F_CT, F_Com, F_ZK^Ω)`-Hybrid Execution Model for Compiled MPC Protocols

This module defines the idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid execution model for compiling
semi-honest `m`-party protocols (`Cslib.Crypto.Protocols.MPC.Protocol`) toward malicious security
with unanimous abort (`Cslib.Crypto.Protocols.MPC.Malicious.RealModel`), as an intermediate
hybrid-model step motivated by [GoldreichMicaliWigderson1987] and [Goldreich2004] toward `#1212`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.fZKProveVerify`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.fZKProveVerify_eq_true_iff`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.fZKProveVerify_sound`: idealized transcript- and
  oracle-authenticated zero-knowledge verification `F_ZK^Ω` relative to locked committed inputs
  and coin tapes, together with its iff characterization and soundness lemma.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.ActiveStrategy`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.ActiveAdversary`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.ActiveAdversaryNoCT`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.UncompiledAdversary`: unified interactive Phase-3
  adversary strategy parameterized by per-party auxiliary witness payloads (`In i × Coins i` for
  compiled `F_ZK^Ω`-enforced rounds, `Unit` for uncompiled `Ω`-only rounds).
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.realHybridExec`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybridRealModel`: real execution in the idealized
  `(F_CT, F_Com, F_ZK^Ω)`-hybrid model and its `MPC.Malicious.RealModel.{0, 1}` packaging.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.realHybridExecNoCT`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.uncompiledRealExec`: weakened (`F_CT`-omitted) and
  uncompiled (`Ω`-only) executions used to separate the hybrid assumptions.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.honestAdversary`: canonical honest adversary passing
  every `F_ZK^Ω` proof without aborting.

## Main results

* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.realSteps_honestRoundStrategy`: honest Phase-3 execution
  matches `steps.evalWith W` identically.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.realHybridExec_honestAdversary`: honest execution in the
  `(F_CT, F_Com, F_ZK^Ω)`-hybrid model matches `proto.evalWith W x` with no aborts.

## Scope

* Reuses `OptFunctionality`, `ExecutionOutcome`, `AbortSimulator`, `idealWithAbort`, and `RealModel`
  from `Cslib.Crypto.Protocols.MPC.Malicious`.
* Formalizes **idealized** `(F_CT, F_Com, F_ZK^Ω)` directly as `PMF`/predicate checks in
  `realHybridExec`, rather than compiling input commitments, coin tossing, or ZK proofs from
  oblivious transfer (`ot14Spec`); full OT-hybrid instantiation and polynomial-time simulator
  certification (`IsPPT`) remain open under `#1212`.
* `fZKProveVerify` models **transcript- and oracle-authenticated** `F_ZK^Ω`: Phase 3 passes party
  `i`'s delivered history `recon i` (including received point-to-point messages and `Ω` outputs) as
  an authenticated statement parameter, and enforces `F_ZK^Ω` on point-to-point messages iff
  `sender ∈ C ∧ receiver ∉ C` (so co-corrupted point-to-point messages between corrupted parties
  never trigger global honest-party aborts). By contrast, `.oracle` checks `parties s ∈ C`
  unconditionally, so an invalid candidate on a purely corrupted oracle call aborts honest parties;
  `UncompiledAdversary` also reuses `ActiveStrategy`, excluding corrupted-to-corrupted `.message`
  deviations. Compiling authenticated/broadcast channels, commitments, coin tossing, and ZK proofs
  down to oblivious transfer (`ot14Spec`) remains open under `#1212`.
* Enforces **unanimous** abort (`fun _ _ => none`), excluding selective abort on `m ≥ 3` parties.
* Citations to [GoldreichMicaliWigderson1987] and [Goldreich2004] rest on metadata and
  chapter-level background only; internal subsection or theorem locators in [Goldreich2004]
  Chapter 7 are not independently audited here (`F_ZK^Ω` authentication is a model choice, not a
  claim of [Goldreich2004]).

## References

* O. Goldreich, S. Micali, and A. Wigderson, *How to play ANY mental game*, Proceedings of the
  19th Annual ACM Symposium on Theory of Computing (STOC '87), pp. 218–229, ACM (1987),
  doi:10.1145/28395.28420 [GoldreichMicaliWigderson1987].
* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press (2004), Chapter 7, doi:10.1017/CBO9780511721656 [Goldreich2004].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.MaliciousGMW

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Probability

/-! ### Ideal `F_ZK^Ω` Check and Step Payload Guard -/

/-- Idealized transcript- and oracle-authenticated zero-knowledge verification `F_ZK^Ω`:
returns `true` iff `wx = xi`, `wr = ri`, and `nextFn (recon wx wr) = val` relative to the locked
input `xi`, coin tape `ri`, and authenticated delivered history `recon`. -/
noncomputable def fZKProveVerify {InI CoinsI StateI Val : Type}
    (xi : InI) (ri : CoinsI) (recon : InI → CoinsI → StateI) (nextFn : StateI → Val)
    (val : Val) (wx : InI) (wr : CoinsI) : Bool :=
  @decide (wx = xi ∧ wr = ri ∧ nextFn (recon wx wr) = val) (Classical.propDecidable _)

/-- Characterization of accepting `F_ZK^Ω` verification `fZKProveVerify`. -/
@[simp]
theorem fZKProveVerify_eq_true_iff {InI CoinsI StateI Val : Type}
    (xi : InI) (ri : CoinsI) (recon : InI → CoinsI → StateI) (nextFn : StateI → Val)
    (val : Val) (wx : InI) (wr : CoinsI) :
    fZKProveVerify xi ri recon nextFn val wx wr = true ↔
      wx = xi ∧ wr = ri ∧ nextFn (recon wx wr) = val := by
  simp [fZKProveVerify]

/-- Soundness of `F_ZK^Ω`: whenever `fZKProveVerify` accepts `(val, wx, wr)` against locked
`(xi, ri)`, the submitted payload `val` equals the honest step output `nextFn (recon xi ri)`. -/
theorem fZKProveVerify_sound {InI CoinsI StateI Val : Type}
    {xi : InI} {ri : CoinsI} {recon : InI → CoinsI → StateI} {nextFn : StateI → Val}
    {val : Val} {wx : InI} {wr : CoinsI}
    (hacc : fZKProveVerify xi ri recon nextFn val wx wr = true) :
    val = nextFn (recon xi ri) := by
  rw [fZKProveVerify_eq_true_iff] at hacc
  rcases hacc with ⟨rfl, rfl, hval⟩
  exact hval.symm

/-- Completeness of `F_ZK^Ω`: honest inputs `(xi, ri)` always verify for `nextFn (recon xi ri)`. -/
@[simp]
theorem fZKProveVerify_honest {InI CoinsI StateI Val : Type}
    (xi : InI) (ri : CoinsI) (recon : InI → CoinsI → StateI) (nextFn : StateI → Val) :
    fZKProveVerify xi ri recon nextFn (nextFn (recon xi ri)) xi ri = true :=
  (fZKProveVerify_eq_true_iff _ _ _ _ _ _ _).mpr ⟨rfl, rfl, rfl⟩

/-- Whether all corrupted parties `i ∈ C` chose to continue (`true`). -/
noncomputable def allCorruptTrue {m : ℕ} (C : Finset (Fin m))
    (f : (i : C) → Bool) : Bool :=
  @decide (∀ i : C, f i = true) (Classical.propDecidable _)

@[simp]
theorem allCorruptTrue_eq_true_iff {m : ℕ} (C : Finset (Fin m)) (f : (i : C) → Bool) :
    allCorruptTrue C f = true ↔ ∀ i : C, f i = true := by
  simp [allCorruptTrue]

/-- When `C = ∅`, `allCorruptTrue C f = true` vacuously. -/
@[simp]
theorem allCorruptTrue_empty {m : ℕ} (f : (i : (∅ : Finset (Fin m))) → Bool) :
    allCorruptTrue (∅ : Finset (Fin m)) f = true :=
  (allCorruptTrue_eq_true_iff _ _).mpr fun i => (Finset.notMem_empty i.val i.property).elim

/-- Boolean decision predicate for whether a guarded slot accepts a candidate under `verify`. -/
noncomputable def guardChecksOk {Val Extra : Type} (p : Prop)
    (cand : p → Option (Val × Extra)) (verify : Val → Extra → Bool) : Bool :=
  @decide (∀ h : p, ∃ v e, cand h = some (v, e) ∧ verify v e = true) (Classical.propDecidable _)

theorem guardChecksOk_eq_true_iff {Val Extra : Type} {p : Prop}
    {cand : p → Option (Val × Extra)} {verify : Val → Extra → Bool} :
    guardChecksOk p cand verify = true ↔
      ∀ h : p, ∃ v e, cand h = some (v, e) ∧ verify v e = true := by
  simp [guardChecksOk]

/-- Per-slot guard resolving a candidate payload under decidable guard `p` (`sender ∈ C ∧
receiver ∉ C` or `parties s ∈ C`). -/
@[expose] def resolveGuard {Val Extra : Type} (p : Prop) [Decidable p]
    (honestVal : Val) (cand : p → Option (Val × Extra)) (verify : Val → Extra → Bool) :
    Option Val :=
  if h : p then
    match cand h with
    | none => none
    | some (v, e) => if verify v e then some v else none
  else some honestVal

theorem resolveGuard_isSome_eq_guardChecksOk {Val Extra : Type} (p : Prop) [Decidable p]
    (honestVal : Val) (cand : p → Option (Val × Extra)) (verify : Val → Extra → Bool) :
    (resolveGuard p honestVal cand verify).isSome = guardChecksOk p cand verify := by
  by_cases hp : p
  · cases hcand : cand hp with
    | none => simp [resolveGuard, guardChecksOk, hp, hcand]
    | some ve =>
      rcases ve with ⟨v, e⟩
      by_cases hv : verify v e = true <;> simp [resolveGuard, guardChecksOk, hp, hcand, hv]
  · simp [resolveGuard, guardChecksOk, hp]

theorem resolveGuard_sound {Val Extra : Type} {p : Prop} [Decidable p]
    {honestVal : Val} {cand : p → Option (Val × Extra)} {verify : Val → Extra → Bool}
    (hsound : ∀ v e, verify v e = true → v = honestVal)
    {h : (resolveGuard p honestVal cand verify).isSome} :
    (resolveGuard p honestVal cand verify).get h = honestVal := by
  by_cases hp : p
  · cases hcand : cand hp with
    | none => simp [resolveGuard, hp, hcand] at h
    | some ve =>
      rcases ve with ⟨v, e⟩
      by_cases hv : verify v e = true
      · simp [resolveGuard, hp, hcand, hsound v e hv]
      · simp [resolveGuard, hp, hcand, hv] at h
  · simp [resolveGuard, hp]

/-! ### Unified Interactive Phase-3 Adversary Strategies and Step Execution -/

/-- Unified interactive Phase-3 adversary strategy along schedule `sc` for coalition `C`.
The auxiliary payload `Extra sender` is `In sender × Coins sender` for `F_ZK^Ω`-enforced hybrid
execution and `Unit` for uncompiled `Ω`-only execution. On point-to-point `.message sender
receiver`, `cand` is supplied iff `sender ∈ C ∧ receiver ∉ C` (sending to an honest party). -/
inductive ActiveStrategy {m : ℕ} {spec : MultiOracleSpec} (Extra : Fin m → Type)
    (C : Finset (Fin m)) (AdvOut : Type) : Schedule m spec → Type → Type 1 where
  /-- End of interaction: adversary chooses per-corrupted-party completion flags and `AdvOut`. -/
  | done {St : Type}
      (finish : St → PMF (((i : C) → Bool) × AdvOut)) :
      ActiveStrategy Extra C AdvOut [] St
  /-- Point-to-point message `sender → receiver`: if `sender ∈ C ∧ receiver ∉ C`, adversary
  submits an optional `(msg, extra)` checked by `verify`. -/
  | message {St StMid StNext : Type} {sender receiver : Fin m} {Msg : Type}
      {sc : Schedule m spec}
      (act : St →
        PMF (((i : C) → Bool) ×
          ((sender ∈ C ∧ receiver ∉ C) → Option (Msg × Extra sender)) × StMid))
      (onAbort : StMid → PMF AdvOut)
      (recv : StMid →
        ((i : C) → (Round.message (spec := spec) sender receiver Msg).Received i.val) →
        PMF StNext)
      (next : ActiveStrategy Extra C AdvOut sc StNext) :
      ActiveStrategy Extra C AdvOut (.message sender receiver Msg :: sc) St
  /-- Joint `k`-ary oracle round: adversary submits an optional `(q, extra)` for each corrupted
  slot `parties s ∈ C`. -/
  | oracle {St StMid StNext : Type} {op : spec.Op}
      {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
      (act : St →
        PMF (((i : C) → Bool) ×
          ((s : Fin (spec.arity op)) → (parties s ∈ C) →
            Option (spec.Query op s × Extra (parties s))) × StMid))
      (onAbort : StMid → PMF AdvOut)
      (recv : StMid → ((i : C) → (Round.oracle op parties).Received i.val) → PMF StNext)
      (next : ActiveStrategy Extra C AdvOut sc StNext) :
      ActiveStrategy Extra C AdvOut (.oracle op parties :: sc) St

/-- Active adversary in the idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid model. -/
structure ActiveAdversary {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) (AdvOut : Type) where
  /-- State carried out of Phase 1 (`F_Com`). -/
  State1 : Type
  /-- State carried out of Phase 2 (`F_CT`). -/
  State2 : Type
  /-- Phase 1 (`F_Com`): choose effective inputs `Option (In i)` for `C`. -/
  phase1Commit : ((i : C) → In i.val) → PMF (((i : C) → Option (In i.val)) × State1)
  /-- Finalizer if any corrupted party refuses input commitment in Phase 1. -/
  onAbort1 : State1 → PMF AdvOut
  /-- Phase 2 (`F_CT`): receive honest-distribution coin tapes `r_C` and decide continuation. -/
  phase2CoinToss : State1 → ((i : C) → Coins i.val) → PMF (((i : C) → Bool) × State2)
  /-- Finalizer if any corrupted party aborts in Phase 2. -/
  onAbort2 : State2 → PMF AdvOut
  /-- Phase 3: `F_ZK^Ω`-enforced interactive strategy starting at `State2`. -/
  phase3 : ActiveStrategy (fun i => In i × Coins i) C AdvOut sc State2

/-- Active adversary in the flawed `(F_Com, F_ZK^Ω)`-hybrid variant omitting `F_CT`. -/
structure ActiveAdversaryNoCT {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) (AdvOut : Type) where
  /-- State carried into Phase 3 after choosing `(x'_C, r'_C)`. -/
  State : Type
  /-- Choose effective inputs `Option (In i)` and self-chosen coin tapes `Coins i` for `C`. -/
  phase12Commit : ((i : C) → In i.val) →
    PMF (((i : C) → Option (In i.val)) × ((i : C) → Coins i.val) × State)
  /-- Finalizer if any corrupted party refuses input commitment. -/
  onAbort : State → PMF AdvOut
  /-- Phase 3: identical `F_ZK^Ω`-enforced interactive strategy. -/
  phase3 : ActiveStrategy (fun i => In i × Coins i) C AdvOut sc State

/-- Active adversary against an uncompiled protocol in the `Ω`-only model
(no `F_Com`/`F_CT`/`F_ZK^Ω`). -/
structure UncompiledAdversary {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) (AdvOut : Type) where
  /-- Initial adversary state type. -/
  State : Type
  /-- Initialize state from `C`'s inputs and coins. -/
  init : ((i : C) → In i.val) → ((i : C) → Coins i.val) → PMF State
  /-- Unchecked interactive strategy along `sc`. -/
  strategy : ActiveStrategy (fun _ => Unit) C AdvOut sc State

/-- Per-party verification predicate used by `execSteps` (`verifyHybrid` vs `verifyUncompiled`). -/
abbrev StepVerify {m : ℕ} (In Coins Extra : Fin m → Type) : Type 1 :=
  ∀ (i : Fin m) {StateI Val : Type},
    In i → Coins i → (In i → Coins i → StateI) → (StateI → Val) → Val → Extra i → Bool

/-- Verification predicate for the idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid execution: runs
`fZKProveVerify` on each witness pair `(wx, wr)`. -/
noncomputable def verifyHybrid {m : ℕ} (In Coins : Fin m → Type) :
    StepVerify In Coins (fun i => In i × Coins i) :=
  fun _ {_ _} xi ri recon nextFn val (wx, wr) => fZKProveVerify xi ri recon nextFn val wx wr

@[simp]
theorem verifyHybrid_apply {m : ℕ} (In Coins : Fin m → Type) (i : Fin m) {StateI Val : Type}
    (xi : In i) (ri : Coins i) (recon : In i → Coins i → StateI) (nextFn : StateI → Val)
    (val : Val) (extra : In i × Coins i) :
    verifyHybrid In Coins i xi ri recon nextFn val extra =
      fZKProveVerify xi ri recon nextFn val extra.1 extra.2 := by
  rfl

/-- Vacuous verification predicate for uncompiled `Ω`-only active execution. -/
def verifyUncompiled {m : ℕ} (In Coins : Fin m → Type) : StepVerify In Coins (fun _ => Unit) :=
  fun _ {_ _} _ _ _ _ _ _ => true

@[simp]
theorem verifyUncompiled_eq {m : ℕ} (In Coins : Fin m → Type) (i : Fin m) {StateI Val : Type}
    (xi : In i) (ri : Coins i) (recon : In i → Coins i → StateI) (nextFn : StateI → Val) :
    verifyUncompiled In Coins i xi ri recon nextFn = fun _ _ => true := by
  rfl

/-- Unified Phase-3 active step evaluator for `steps : Steps State Out sc` parameterized by
verification predicate `verify`. -/
noncomputable def execSteps {m : ℕ} {spec : MultiOracleSpec}
    {In Coins Extra State Out : Fin m → Type} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA : Type}
    (verify : StepVerify In Coins Extra) (steps : Steps State Out sc) (W : MultiOracleWorld spec)
    (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (strat : ActiveStrategy Extra C AdvOut sc StA) (stA : StA) :
    PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  match steps, strat with
  | .done output, .done finish =>
    (finish stA).map fun ⟨finOk, a⟩ =>
      ⟨fun i _ => if allCorruptTrue C finOk then
        some (output i (recon i (comX i) (comR i))) else none, a⟩
  | .message (sender := sender) (receiver := receiver) send next,
      .message act onAbort recvA nextStrat =>
    (act stA).bind fun ⟨cont, cand, stMid⟩ =>
      let msgOpt := resolveGuard (sender ∈ C ∧ receiver ∉ C)
        (send (recon sender (comX sender) (comR sender))) cand
        (verify sender (comX sender) (comR sender) (recon sender) send)
      if h : allCorruptTrue C cont = true ∧ msgOpt.isSome then
        let r_head := Round.deliverMessage (spec := spec) (sender := sender) (msgOpt.get h.2)
        (recvA stMid (fun i => r_head i.val)).bind fun stNext =>
          execSteps verify next W comX comR (fun i xi ri => (recon i xi ri, r_head i))
            nextStrat stNext
      else
        (onAbort stMid).map fun a => ⟨fun _ _ => none, a⟩
  | .oracle (op := op) (parties := parties) query next, .oracle act onAbort recvA nextStrat =>
    (act stA).bind fun ⟨cont, cand, stMid⟩ =>
      let slotCheck (s : Fin (spec.arity op)) : Option (spec.Query op s) :=
        resolveGuard (parties s ∈ C)
          (query s (recon (parties s) (comX (parties s)) (comR (parties s))))
          (cand s) (verify (parties s) (comX (parties s)) (comR (parties s))
            (recon (parties s)) (query s))
      if hall : allCorruptTrue C cont = true ∧ ∀ s, (slotCheck s).isSome then
        let queries : (s : Fin (spec.arity op)) → spec.Query op s :=
          fun s => (slotCheck s).get (hall.2 s)
        (ProbComp.eval (W op queries)).bind fun ans =>
          let r_head := Round.deliverOracle parties ans
          (recvA stMid (fun i => r_head i.val)).bind fun stNext =>
            execSteps verify next W comX comR (fun i xi ri => (recon i xi ri, r_head i))
              nextStrat stNext
      else
        (onAbort stMid).map fun a => ⟨fun _ _ => none, a⟩

@[simp]
theorem execSteps_done {m : ℕ} {spec : MultiOracleSpec}
    {In Coins Extra State Out : Fin m → Type} {C : Finset (Fin m)} {AdvOut StA : Type}
    (verify : StepVerify In Coins Extra) (output : (i : Fin m) → State i → Out i)
    (W : MultiOracleWorld spec) (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (finish : StA → PMF (((i : C) → Bool) × AdvOut)) (stA : StA) :
    execSteps verify (Steps.done (spec := spec) output) W comX comR recon
        (ActiveStrategy.done finish) stA =
      (finish stA).map fun ⟨finOk, a⟩ =>
        ⟨fun i _ => if allCorruptTrue C finOk then
          some (output i (recon i (comX i) (comR i))) else none, a⟩ := by
  rw [execSteps]

theorem execSteps_message {m : ℕ} {spec : MultiOracleSpec}
    {In Coins Extra State Out : Fin m → Type} {sender receiver : Fin m} {Msg : Type}
    {sc : Schedule m spec} {C : Finset (Fin m)} {AdvOut StA StMid StNext : Type}
    (verify : StepVerify In Coins Extra) (send : State sender → Msg)
    (next : Steps
      (fun i => State i × (Round.message (spec := spec) sender receiver Msg).Received i) Out sc)
    (W : MultiOracleWorld spec) (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (act : StA → PMF (((i : C) → Bool) ×
      ((sender ∈ C ∧ receiver ∉ C) → Option (Msg × Extra sender)) × StMid))
    (onAbort : StMid → PMF AdvOut)
    (recvA : StMid →
      ((i : C) → (Round.message (spec := spec) sender receiver Msg).Received i.val) → PMF StNext)
    (nextStrat : ActiveStrategy Extra C AdvOut sc StNext) (stA : StA) :
    execSteps verify (Steps.message send next) W comX comR recon
        (ActiveStrategy.message act onAbort recvA nextStrat) stA =
      (act stA).bind fun ⟨cont, cand, stMid⟩ =>
        let msgOpt := resolveGuard (sender ∈ C ∧ receiver ∉ C)
          (send (recon sender (comX sender) (comR sender))) cand
          (verify sender (comX sender) (comR sender) (recon sender) send)
        if h : allCorruptTrue C cont = true ∧ msgOpt.isSome then
          let r_head := Round.deliverMessage (spec := spec) (sender := sender) (msgOpt.get h.2)
          (recvA stMid (fun i => r_head i.val)).bind fun stNext =>
            execSteps verify next W comX comR (fun i xi ri => (recon i xi ri, r_head i))
              nextStrat stNext
        else (onAbort stMid).map fun a => ⟨fun _ _ => none, a⟩ := by
  rw [execSteps]

theorem execSteps_oracle {m : ℕ} {spec : MultiOracleSpec}
    {In Coins Extra State Out : Fin m → Type} {op : spec.Op}
    {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA StMid StNext : Type}
    (verify : StepVerify In Coins Extra)
    (query : (s : Fin (spec.arity op)) → State (parties s) → spec.Query op s)
    (next : Steps (fun i => State i × (Round.oracle op parties).Received i) Out sc)
    (W : MultiOracleWorld spec) (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (act : StA → PMF (((i : C) → Bool) ×
      ((s : Fin (spec.arity op)) → (parties s ∈ C) →
        Option (spec.Query op s × Extra (parties s))) × StMid))
    (onAbort : StMid → PMF AdvOut)
    (recvA : StMid → ((i : C) → (Round.oracle op parties).Received i.val) → PMF StNext)
    (nextStrat : ActiveStrategy Extra C AdvOut sc StNext) (stA : StA) :
    execSteps verify (Steps.oracle query next) W comX comR recon
        (ActiveStrategy.oracle act onAbort recvA nextStrat) stA =
      (act stA).bind fun ⟨cont, cand, stMid⟩ =>
        let slotCheck (s : Fin (spec.arity op)) : Option (spec.Query op s) :=
          resolveGuard (parties s ∈ C)
            (query s (recon (parties s) (comX (parties s)) (comR (parties s))))
            (cand s) (verify (parties s) (comX (parties s)) (comR (parties s))
              (recon (parties s)) (query s))
        if hall : allCorruptTrue C cont = true ∧ ∀ s, (slotCheck s).isSome then
          let queries : (s : Fin (spec.arity op)) → spec.Query op s :=
            fun s => (slotCheck s).get (hall.2 s)
          (ProbComp.eval (W op queries)).bind fun ans =>
            let r_head := Round.deliverOracle parties ans
            (recvA stMid (fun i => r_head i.val)).bind fun stNext =>
              execSteps verify next W comX comR (fun i xi ri => (recon i xi ri, r_head i))
                nextStrat stNext
        else (onAbort stMid).map fun a => ⟨fun _ _ => none, a⟩ := by
  rw [execSteps]

/-- Real execution of an `F_ZK^Ω`-compiled protocol `proto` in the idealized
`(F_CT, F_Com, F_ZK^Ω)`-hybrid model. -/
noncomputable def realHybridExec {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : ActiveAdversary proto C AdvOut) (x : (i : Fin m) → In i) :
    PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  (A.phase1Commit (C.restrict x)).bind fun ⟨comC, st1⟩ =>
    if hcom : ∀ i : C, (comC i).isSome then
      let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun comR =>
        (A.phase2CoinToss st1 (fun i => comR i.val)).bind fun ⟨ok2, st2⟩ =>
          if allCorruptTrue C ok2 then
            execSteps (verifyHybrid In Coins) proto.steps W (patchInput C x x'C) comR
              (fun _ xi ri => (xi, ri)) A.phase3 st2
          else
            (A.onAbort2 st2).map fun a => ⟨fun _ _ => none, a⟩
    else
      (A.onAbort1 st1).map fun a => ⟨fun _ _ => none, a⟩

theorem realHybridExec_eq {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : ActiveAdversary proto C AdvOut) (x : (i : Fin m) → In i) :
    realHybridExec proto W C A x =
      (A.phase1Commit (C.restrict x)).bind fun ⟨comC, st1⟩ =>
        if hcom : ∀ i : C, (comC i).isSome then
          let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
          (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun comR =>
            (A.phase2CoinToss st1 (fun i => comR i.val)).bind fun ⟨ok2, st2⟩ =>
              if allCorruptTrue C ok2 then
                execSteps (verifyHybrid In Coins) proto.steps W (patchInput C x x'C) comR
                  (fun _ xi ri => (xi, ri)) A.phase3 st2
              else
                (A.onAbort2 st2).map fun a => ⟨fun _ _ => none, a⟩
        else
          (A.onAbort1 st1).map fun a => ⟨fun _ _ => none, a⟩ := by
  rfl

/-- Real execution of the flawed `(F_Com, F_ZK^Ω)`-hybrid variant omitting `F_CT`. -/
noncomputable def realHybridExecNoCT {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : ActiveAdversaryNoCT proto C AdvOut) (x : (i : Fin m) → In i) :
    PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  (A.phase12Commit (C.restrict x)).bind fun ⟨comC, r'C, st⟩ =>
    if hcom : ∀ i : C, (comC i).isSome then
      let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun rHon =>
        execSteps (verifyHybrid In Coins) proto.steps W (patchInput C x x'C)
          (patchInput C rHon r'C) (fun _ xi ri => (xi, ri)) A.phase3 st
    else
      (A.onAbort st).map fun a => ⟨fun _ _ => none, a⟩

theorem realHybridExecNoCT_eq {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : ActiveAdversaryNoCT proto C AdvOut) (x : (i : Fin m) → In i) :
    realHybridExecNoCT proto W C A x =
      (A.phase12Commit (C.restrict x)).bind fun ⟨comC, r'C, st⟩ =>
        if hcom : ∀ i : C, (comC i).isSome then
          let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
          (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun rHon =>
            execSteps (verifyHybrid In Coins) proto.steps W (patchInput C x x'C)
              (patchInput C rHon r'C) (fun _ xi ri => (xi, ri)) A.phase3 st
        else
          (A.onAbort st).map fun a => ⟨fun _ _ => none, a⟩ := by
  rfl

/-- Real execution of an uncompiled protocol in the `Ω`-only model
(without `F_Com`/`F_CT`/`F_ZK^Ω`). -/
noncomputable def uncompiledRealExec {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : UncompiledAdversary proto C AdvOut) (x : (i : Fin m) → In i) :
    PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun r =>
    (A.init (C.restrict x) (C.restrict r)).bind fun stA =>
      execSteps (verifyUncompiled In Coins) proto.steps W x r (fun _ xi ri => (xi, ri))
        A.strategy stA

theorem uncompiledRealExec_eq {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : UncompiledAdversary proto C AdvOut) (x : (i : Fin m) → In i) :
    uncompiledRealExec proto W C A x =
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun r =>
        (A.init (C.restrict x) (C.restrict r)).bind fun stA =>
          execSteps (verifyUncompiled In Coins) proto.steps W x r (fun _ xi ri => (xi, ri))
            A.strategy stA := by
  rfl

/-! ### Canonical Honest Strategy (`honestAdversary`) -/

/-- Canonical honest Phase-3 strategy for coalition `C`: maintains `(x_C, r_C, state_C)`, never
aborts, and submits honest next messages / oracle queries with valid witnesses `(x_i, r_i)`. -/
noncomputable def honestRoundStrategy {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sc : Schedule m spec}
    (steps : Steps State Out sc) (C : Finset (Fin m)) :
    ActiveStrategy (fun i => In i × Coins i) C Unit sc
      ((i : C) → In i.val × Coins i.val × State i.val) :=
  match steps with
  | .done _ =>
    .done (fun _ => PMF.pure (fun _ => true, ()))
  | .message (sender := sender) send next =>
    .message
      (fun st => PMF.pure (fun _ => true,
        fun h =>
          let (xi, ri, si) := st ⟨sender, h.1⟩
          some (send si, xi, ri),
        st))
      (fun _ => PMF.pure ())
      (fun st recvC => PMF.pure fun i =>
        let (xi, ri, si) := st i
        (xi, ri, (si, recvC i)))
      (honestRoundStrategy next C)
  | .oracle (parties := parties) query next =>
    .oracle
      (fun st => PMF.pure (fun _ => true,
        fun s hs =>
          let (xi, ri, si) := st ⟨parties s, hs⟩
          some (query s si, xi, ri),
        st))
      (fun _ => PMF.pure ())
      (fun st recvC => PMF.pure fun i =>
        let (xi, ri, si) := st i
        (xi, ri, (si, recvC i)))
      (honestRoundStrategy next C)

/-- Canonical honest adversary in the `(F_CT, F_Com, F_ZK^Ω)`-hybrid model: commits true inputs
`some (x_i)` in `F_Com`, accepts `F_CT`, and follows `honestRoundStrategy` in Phase 3. -/
noncomputable def honestAdversary {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) : ActiveAdversary proto C Unit where
  State1 := (i : C) → In i.val
  State2 := (i : C) → In i.val × Coins i.val × (In i.val × Coins i.val)
  phase1Commit xC := PMF.pure (fun i => some (xC i), xC)
  onAbort1 _ := PMF.pure ()
  phase2CoinToss xC rC := PMF.pure (fun _ => true, fun i => (xC i, rC i, (xC i, rC i)))
  onAbort2 _ := PMF.pure ()
  phase3 := honestRoundStrategy proto.steps C

/-- Packaging `realHybridExec` directly as an `MPC.Malicious.RealModel.{0, 1}`. -/
@[expose] noncomputable def idealHybridRealModel {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec) :
    RealModel.{0, 1} (Fin m) In Out where
  Adv C := Σ AdvOut : Type, ActiveAdversary proto C AdvOut
  baseline C := ⟨Unit, honestAdversary proto C⟩
  AdvOut a := a.1
  exec a x := realHybridExec proto W _ a.2 x

private theorem resolveGuard_honest {m : ℕ} {In Coins : Fin m → Type} (i : Fin m)
    {StateI Val : Type} (p : Prop) [Decidable p]
    (xi : In i) (ri : Coins i) (recon : In i → Coins i → StateI) (nextFn : StateI → Val) :
    resolveGuard p (nextFn (recon xi ri))
      (fun _ => some (nextFn (recon xi ri), xi, ri))
      (verifyHybrid In Coins i xi ri recon nextFn) =
      some (nextFn (recon xi ri)) := by
  by_cases hp : p <;> simp [resolveGuard, verifyHybrid, fZKProveVerify, hp]

/-- Honest Phase-3 execution (`honestRoundStrategy`) passes every `F_ZK^Ω` proof with probability
`1`, never aborts, and matches `steps.evalWith W` on `(comX, comR)` identically. -/
theorem realSteps_honestRoundStrategy {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sc : Schedule m spec}
    (steps : Steps State Out sc) (W : MultiOracleWorld spec) (C : Finset (Fin m))
    (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i) :
    execSteps (verifyHybrid In Coins) steps W comX comR recon (honestRoundStrategy steps C)
        (fun i => (comX i.val, comR i.val, recon i.val (comX i.val) (comR i.val))) =
      (steps.evalWith W (fun i => recon i (comX i) (comR i))).map fun recv =>
        ⟨fun i _ => some (steps.outputAt i (recon i (comX i) (comR i)) (recv i)), ()⟩ := by
  induction steps with
  | done output =>
    simp [honestRoundStrategy, Steps.outputAt]
  | message send next ih =>
    rename_i sender receiver Msg sc'
    dsimp only [honestRoundStrategy]
    rw [execSteps_message, PMF.pure_bind]
    have hopt := resolveGuard_honest sender (sender ∈ C ∧ receiver ∉ C)
      (comX sender) (comR sender) (recon sender) send
    simp only [allCorruptTrue, implies_true, decide_true, hopt, Option.isSome_some,
      Option.get_some, and_self, ↓reduceDIte, PMF.pure_bind, Steps.evalWith_message, PMF.map_comp]
    exact ih (fun i xi ri => (recon i xi ri,
      Round.deliverMessage (send (recon sender (comX sender) (comR sender))) i))
  | oracle query next ih =>
    rename_i op parties sc'
    dsimp only [honestRoundStrategy]
    rw [execSteps_oracle, PMF.pure_bind]
    have hopt (s : Fin (spec.arity op)) := resolveGuard_honest (parties s) (parties s ∈ C)
      (comX (parties s)) (comR (parties s)) (recon (parties s)) (query s)
    simp only [allCorruptTrue, implies_true, decide_true, hopt, Option.isSome_some,
      Option.get_some, and_self, ↓reduceDIte, Steps.evalWith_oracle, PMF.map_bind,
      PMF.pure_bind, PMF.map_comp]
    exact congrArg (PMF.bind _) (funext fun ans =>
      ih (fun i xi ri => (recon i xi ri, Round.deliverOracle parties ans i)))

/-- Honest `(F_CT, F_Com, F_ZK^Ω)`-hybrid execution matches `proto.evalWith W x` cleanly. -/
theorem realHybridExec_honestAdversary {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) (x : (i : Fin m) → In i) :
    realHybridExec proto W C (honestAdversary proto C) x =
      (proto.evalWith W x).map fun r => ⟨fun i _ => some (r.2 i), ()⟩ := by
  rw [realHybridExec_eq]
  dsimp only [honestAdversary]
  rw [PMF.pure_bind]
  dsimp only
  split_ifs with hcom
  · simp only [Option.get_some]
    rw [patchInput_restrict, Protocol.evalWith_eq, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun comR => ?_)
    dsimp only [Function.comp_def, Finset.restrict]
    rw [PMF.pure_bind]
    dsimp only
    simp only [allCorruptTrue_eq_true_iff, implies_true, ↓reduceIte]
    rw [realSteps_honestRoundStrategy, PMF.map_comp]
    rfl
  · exfalso; exact hcom fun _ => rfl

end Cslib.Crypto.Protocols.MPC.MaliciousGMW
