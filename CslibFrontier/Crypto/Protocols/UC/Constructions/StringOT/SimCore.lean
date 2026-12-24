/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.ComposeStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.LinearMask
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Languages.Probabilistic.QueryCount.Uniform
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Eager Real Machine and Straight-Line Simulator for String OT

This module defines the eager deterministic dynamic-session reduction (`stringOTRealEager`) of
`corruptRouter C (stringOTProtocol len κ C)`, the single-step `closeEval` equations for the real
execution, and the universal constant-budget (`≤ 8`) straight-line simulator `stringOTSim len`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.StringOTCompNetQ`, `Cslib.Crypto.Protocols.UC.StringOTCompNetR`:
  composed network query and reply types of `stringOTProtocol`.
* `Cslib.Crypto.Protocols.UC.stringOTSim`: universal straight-line dummy-adversary simulator
  handling all four static corruption sets `C : Finset (Fin 2)` in at most `8` calls per activation.

## Main results

* `Cslib.Crypto.Protocols.UC.stringOTSim_polyBounded`: `(stringOTSim len).PolyBounded 8`.
* `Cslib.Crypto.Protocols.UC.StringOT.eval_exec_stringOT_of_kernel`,
  `Cslib.Crypto.Protocols.UC.StringOT.closeTo_exec_stringOT_of_kernel`: kernel-based exact and
  budgeted statistical closeness bridges from `stringOTProtocol` to `fotFixedLen` with
  `stringOTSim`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open Cslib.BitString
open Cslib.Crypto.Protocols.UC.StringOT
open scoped Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.StringOT

attribute [stringot_simps]
  liftDynParty_pure liftDynParty_bind liftDynParty_query
  closeEval_runFrom_liftDynParty_sample_bind
  ProbOracleComp.runWith_bind ProbOracleComp.runWith_pure ProbOracleComp.runWith_sample
  PMF.pure_bind PMF.pure_map PMF.map_bind PMF.bind_map PMF.bind_bind PMF.map_comp PMF.bind_pure
  Function.comp_def eval_uniformBits ProbComp.eval_pure ProbComp.eval_uniform
  ProbComp.eval_sampleFinset

/-- Composed network query type of `stringOTProtocol len`. -/
abbrev StringOTCompNetQ : Type :=
  DynNetQ ℕ StringOTNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)

/-- Composed network reply type of `stringOTProtocol len`. -/
abbrev StringOTCompNetR : Type :=
  StringOTNetR ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply

namespace StringOT

/-! ### Eager dynamic-session real machine and bit-OT loop semantics -/

/-- Pure party-port transition of `fot Bool`. -/
@[expose] def fotBoolInput (i : Fin 2) (x : OTInput Bool) (s : OTState Bool) :
    Option (OTOutput Bool) × OTState Bool :=
  if i = 0 then
    match x with
    | .send msgs =>
      if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs }) else (none, s)
    | _ => (none, s)
  else
    match x with
    | .choose b =>
      if s.receiverChoice.isNone then (none, { s with receiverChoice := some b }) else (none, s)
    | .query => (s.receiverOutput, s)
    | _ => (none, s)

/-- Pure backdoor transition of `fot Bool`. -/
@[expose] def fotBoolBackdoor (q : OTBackdoor) (s : OTState Bool) :
    OTBackdoorReply × OTState Bool :=
  match q with
  | .query => (.status s.status, s)
  | .deliver =>
    if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
      (.ack, { s with delivered := true })
    else (.ack, s)
  | .abort => if !s.delivered then (.ack, { s with aborted := true }) else (.ack, s)

/-- Backdoor query of `fot Bool` returns `.status s.status` without modifying state. -/
@[simp, scoped grind =] theorem fotBoolBackdoor_query (s : OTState Bool) :
    fotBoolBackdoor .query s = (.status s.status, s) := rfl

private theorem fotBool_onInput_eq (i : Fin 2) (x : OTInput Bool) (s : OTState Bool) :
    ((fot Bool).onInput i x).run s = pure (fotBoolInput i x s) := by
  fin_cases i <;> cases x <;> dsimp [fot, fotBoolInput, StateT.run] <;> split_ifs <;> rfl

private theorem fotBool_onBackdoor_eq (q : OTBackdoor) (s : OTState Bool) :
    ((fot Bool).onBackdoor q).run s = pure (fotBoolBackdoor q s) := by
  cases q <;> dsimp [fot, fotBoolBackdoor, StateT.run] <;> split_ifs <;> rfl

/-- Eager deterministic dynamic-session router for `fot Bool` (`State := ℕ → OTState Bool`). -/
abbrev eagerDynRouter (C : Finset (Fin 2)) :=
  eagerDynSessionRouter (SID := ℕ) C ({} : OTState Bool) fotBoolInput fotBoolBackdoor

/-- Eager-subroutine real machine equivalent to `corruptRouter C (stringOTProtocol len κ C)`. -/
abbrev stringOTRealEager (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  corruptRouter C ((dynHybridWrap (stringOTHybrid len κ C)).comp (eagerDynRouter C))

/-- Running `corruptRouter C (stringOTProtocol len κ C)` equals running the eager-subroutine
machine `stringOTRealEager len κ C`. -/
theorem eval_run_corruptRouter_stringOTProtocol_eq_eager (len : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) Bool) :
    ((corruptRouter C (stringOTProtocol len κ C)).run prog).eval =
      ((stringOTRealEager len κ C).run prog).eval :=
  eval_run_corruptRouter_composeDyn_eq_eager (stringOTHybrid len) (fot Bool) κ C
    rfl fotBool_onInput_eq fotBool_onBackdoor_eq prog

/-- Pure effect of `sendBitOTLoop r0 r1 k` on eager `ℕ → OTState Bool`. -/
@[expose] def sendSubState (r0 r1 : List Bool) (k : ℕ) (sub : ℕ → OTState Bool) :
    ℕ → OTState Bool := fun sid =>
  if sid < k then
    if (sub sid).senderMsgs.isNone then
      { sub sid with senderMsgs := some ⟨r0.getD sid false, r1.getD sid false⟩ }
    else sub sid
  else sub sid

/-- `sendSubState` for `0` sessions leaves `sub` unchanged. -/
@[simp, scoped grind =] theorem sendSubState_zero (r0 r1 : List Bool) (sub : ℕ → OTState Bool) :
    sendSubState r0 r1 0 sub = sub :=
  funext fun sid => by simp [sendSubState]

/-- `sendSubState` updates sessions below `k` when `senderMsgs` is `none`. -/
@[scoped grind =] theorem sendSubState_apply_of_lt (r0 r1 : List Bool) {k sid : ℕ}
    (h : sid < k) (sub : ℕ → OTState Bool) :
    sendSubState r0 r1 k sub sid =
      if (sub sid).senderMsgs.isNone then
        { sub sid with senderMsgs := some ⟨r0.getD sid false, r1.getD sid false⟩ }
      else sub sid := by
  simp [sendSubState, h]

/-- `sendSubState` leaves sessions `≥ k` unchanged. -/
@[scoped grind =] theorem sendSubState_apply_of_ge (r0 r1 : List Bool) {k sid : ℕ}
    (h : k ≤ sid) (sub : ℕ → OTState Bool) :
    sendSubState r0 r1 k sub sid = sub sid := by
  simp [sendSubState, Nat.not_lt.mpr h]

/-- Pure effect of `chooseBitOTLoop b k` on eager `ℕ → OTState Bool`. -/
@[expose] def chooseSubState (b : Bool) (k : ℕ) (sub : ℕ → OTState Bool) :
    ℕ → OTState Bool := fun sid =>
  if sid < k then
    if (sub sid).receiverChoice.isNone then
      { sub sid with receiverChoice := some b }
    else sub sid
  else sub sid

/-- `chooseSubState` for `0` sessions leaves `sub` unchanged. -/
@[simp, scoped grind =] theorem chooseSubState_zero (b : Bool) (sub : ℕ → OTState Bool) :
    chooseSubState b 0 sub = sub :=
  funext fun sid => by simp [chooseSubState]

/-- `chooseSubState` updates sessions below `k` when `receiverChoice` is `none`. -/
@[scoped grind =] theorem chooseSubState_apply_of_lt (b : Bool) {k sid : ℕ}
    (h : sid < k) (sub : ℕ → OTState Bool) :
    chooseSubState b k sub sid =
      if (sub sid).receiverChoice.isNone then
        { sub sid with receiverChoice := some b }
      else sub sid := by
  simp [chooseSubState, h]

/-- `chooseSubState` leaves sessions `≥ k` unchanged. -/
@[scoped grind =] theorem chooseSubState_apply_of_ge (b : Bool) {k sid : ℕ}
    (h : k ≤ sid) (sub : ℕ → OTState Bool) :
    chooseSubState b k sub sid = sub sid := by
  simp [chooseSubState, Nat.not_lt.mpr h]

/-- Pure result of `pollBitOTLoop k` on eager `ℕ → OTState Bool`. -/
@[expose] def pollSubState (sub : ℕ → OTState Bool) : ℕ → OTPollResult
  | 0 => .ready []
  | k + 1 =>
    match pollSubState sub k, (sub k).receiverOutput with
    | .aborted, _ => .aborted
    | _, some .aborted => .aborted
    | .ready bits, some (.delivered bit) => .ready (bits ++ [bit])
    | _, _ => .pending

/-- Polling `0` sessions yields `.ready []`. -/
@[simp, scoped grind =] theorem pollSubState_zero (sub : ℕ → OTState Bool) :
    pollSubState sub 0 = .ready [] := rfl

private theorem eagerDynRouter_handle_inl {C : Finset (Fin 2)} (sid : ℕ) (i : Fin 2)
    (x : OTInput Bool) (sub : ℕ → OTState Bool) :
    ((eagerDynRouter C).handle (sid, Sum.inl (i, x))).run sub =
      if i ∈ C then pure (none, sub)
      else let p := fotBoolInput i x (sub sid); pure (p.1, Function.update sub sid p.2) :=
  (Machine.runFrom_query (eagerDynRouter C) (sid, Sum.inl (i, x)) sub).symm.trans
    (runFrom_eagerDynSessionRouter_query_inl C ({} : OTState Bool) fotBoolInput fotBoolBackdoor
      sid i x sub)

private theorem eagerDynRouter_handle_inr {C : Finset (Fin 2)} (sid : ℕ)
    (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor) (sub : ℕ → OTState Bool) :
    ((eagerDynRouter C).handle (sid, Sum.inr sq)).run sub =
      pure (let p := routedPure C fotBoolInput fotBoolBackdoor sq (sub sid)
        (p.1, Function.update sub sid p.2)) :=
  (Machine.runFrom_query (eagerDynRouter C) (sid, Sum.inr sq) sub).symm.trans
    (runFrom_eagerDynSessionRouter_query_inr C ({} : OTState Bool) fotBoolInput fotBoolBackdoor
      sid sq sub)

/-- Running `eagerDynRouter C` on `sendBitOTLoop r0 r1 k` for honest sender `0 ∉ C` updates
subroutine states purely via `sendSubState`. -/
private theorem runFrom_eagerDynRouter_sendBitOTLoop {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (r0 r1 : List Bool) :
    ∀ (k : ℕ) (sub : ℕ → OTState Bool),
      (eagerDynRouter C).runFrom (liftDynParty (sendBitOTLoop r0 r1 k)) sub =
        pure ((), sendSubState r0 r1 k sub)
  | 0, sub => by uc_norm [sendBitOTLoop_zero, liftDynParty_pure, sendSubState_zero]
  | k + 1, sub => by
    rw [sendBitOTLoop]
    uc_norm [stringot_simps, runFrom_eagerDynRouter_sendBitOTLoop h0 r0 r1 k sub,
      eagerDynRouter_handle_inl, h0, ↓reduceIte, fotBoolInput]
    exact congrArg (fun f => pure ((), f)) <| funext fun sid => by
      by_cases hk : sid = k
      · simp only [sendSubState, hk, lt_add_one, ↓reduceIte, Function.update_self, lt_irrefl]
        split_ifs <;> rfl
      · grind [Function.update_of_ne]

private theorem runFrom_eagerDynRouter_chooseBitOTLoop {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (b : Bool) :
    ∀ (k : ℕ) (sub : ℕ → OTState Bool),
      (eagerDynRouter C).runFrom (liftDynParty (chooseBitOTLoop b k)) sub =
        pure ((), chooseSubState b k sub)
  | 0, sub => by uc_norm [chooseBitOTLoop_zero, liftDynParty_pure, chooseSubState_zero]
  | k + 1, sub => by
    rw [chooseBitOTLoop]
    uc_norm [stringot_simps, runFrom_eagerDynRouter_chooseBitOTLoop h1 b k sub,
      eagerDynRouter_handle_inl, h1, ↓reduceIte, fotBoolInput, show (1 : Fin 2) ≠ 0 by decide]
    exact congrArg (fun f => pure ((), f)) <| funext fun sid => by
      by_cases hk : sid = k
      · simp only [chooseSubState, hk, lt_add_one, ↓reduceIte, Function.update_self, lt_irrefl]
        split_ifs <;> rfl
      · grind [Function.update_of_ne]

private theorem runFrom_eagerDynRouter_pollBitOTLoop {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) :
    ∀ (k : ℕ) (sub : ℕ → OTState Bool),
      (eagerDynRouter C).runFrom (liftDynParty (pollBitOTLoop k)) sub =
        pure (pollSubState sub k, sub)
  | 0, sub => by uc_norm [pollBitOTLoop_zero, liftDynParty_pure, pollSubState_zero]
  | k + 1, sub => by
    rw [pollBitOTLoop]
    uc_norm [stringot_simps, runFrom_eagerDynRouter_pollBitOTLoop h1 k sub,
      eagerDynRouter_handle_inl, h1, ↓reduceIte, fotBoolInput, show (1 : Fin 2) ≠ 0 by decide,
      Function.update_eq_self, pollSubState]
    cases pollSubState sub k <;> rcases (sub k).receiverOutput with _ | (_ | _) <;> rfl

private theorem receiverOutput_eq_aborted_iff {st : OTState Bool} :
    st.receiverOutput = some .aborted ↔ st.aborted = true := by
  rcases st with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> simp [OTState.receiverOutput]

private theorem pollSubState_eq_aborted_iff {sub : ℕ → OTState Bool} {k : ℕ} :
    pollSubState sub k = .aborted ↔ ∃ i < k, (sub i).aborted = true := by
  induction k with
  | zero => simp [pollSubState]
  | succ k ih =>
    simp only [pollSubState, Nat.lt_succ_iff]
    have := @receiverOutput_eq_aborted_iff (sub k)
    cases hp : pollSubState sub k <;> rcases hok : (sub k).receiverOutput with _ | (_ | _) <;> grind

theorem pollSubState_eq_ready {sub : ℕ → OTState Bool} {k : ℕ} {bits : ℕ → Bool}
    (h : ∀ i < k, (sub i).receiverOutput = some (.delivered (bits i))) :
    pollSubState sub k = .ready (List.ofFn fun i : Fin k => bits i.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pollSubState, ih (fun i hi => h i (by omega)), h k (by omega), List.ofFn_succ',
      List.concat_eq_append]
    rfl

private theorem pollSubState_eq_pending {sub : ℕ → OTState Bool} {k : ℕ}
    (hnoAb : ∀ i < k, (sub i).aborted = false)
    (hpend : ∃ i < k, (sub i).delivered = false) :
    pollSubState sub k = .pending := by
  induction k with
  | zero => grind
  | succ k ih =>
    have hnoK : (sub k).aborted = false := hnoAb k (by omega)
    rw [pollSubState]
    by_cases hpk : ∃ i < k, (sub i).delivered = false
    · rw [ih (fun i hi => hnoAb i (by omega)) hpk]
      rcases hok : (sub k).receiverOutput with _ | (_ | _) <;>
        first | rfl | exact absurd (receiverOutput_eq_aborted_iff.mp hok) (by simp [hnoK])
    · obtain ⟨i, hi, hnd⟩ := hpend
      obtain rfl : i = k := by grind
      rw [show (sub i).receiverOutput = none by simp [OTState.receiverOutput, hnoK, hnd]]
      cases hp : pollSubState sub i <;>
        first | rfl | (obtain ⟨j, hj, hab⟩ := pollSubState_eq_aborted_iff.mp hp; grind)

/-! ### Simulator state and straight-line handlers -/

/-- Internal state of `stringOTSim len κ C` for `N := stringOTCount len κ`. -/
structure StringOTSimState (N : ℕ) : Type where
  /-- Simulated per-session state of dynamic `fot Bool` instances. -/
  sub : ℕ → OTState Bool := fun _ => {}
  /-- Wire ciphertext emitted by the honest sender, if `readCipher` has fired. -/
  sentCipher : Option StringOTCipher := none
  /-- Wire ciphertext delivered to the honest receiver, if any. -/
  recvCipher : Option StringOTCipher := none
  /-- Whether the outer receiver-abort backdoor has fired. -/
  outerAborted : Bool := false
  /-- Whether the simulator has already triggered ideal `fotFixedLen` delivery. -/
  idealDelivered : Bool := false
  /-- Whether the simulator has already triggered ideal `fotFixedLen` abort. -/
  idealAborted : Bool := false
  /-- Coordinates in `Fin N` whose branch-`0` random mask bits have been revealed to corrupt `1`. -/
  rev0 : Finset (Fin N) := ∅
  /-- Coordinates in `Fin N` whose branch-`1` random mask bits have been revealed to corrupt `1`. -/
  rev1 : Finset (Fin N) := ∅
  /-- Recorded branch-`0` mask bit values on `rev0`. -/
  val0 : BitString N := 0
  /-- Recorded branch-`1` mask bit values on `rev1`. -/
  val1 : BitString N := 0
  /-- Extracted branch bit and sampled full preimage once corrupt `1` collapses one branch. -/
  extracted : Option (Bool × BitString N) := none

/-- Revealed coordinate set for branch `b` (`false ↦ rev0`, `true ↦ rev1`). -/
@[expose] def StringOTSimState.rev {N : ℕ} (s : StringOTSimState N) (b : Bool) : Finset (Fin N) :=
  if b then s.rev1 else s.rev0

/-- Branch-`false` revealed coordinate set projects `rev0`. -/
@[simp, scoped grind =] theorem StringOTSimState.rev_false {N : ℕ} (s : StringOTSimState N) :
    s.rev false = s.rev0 := rfl

/-- Branch-`true` revealed coordinate set projects `rev1`. -/
@[simp, scoped grind =] theorem StringOTSimState.rev_true {N : ℕ} (s : StringOTSimState N) :
    s.rev true = s.rev1 := rfl

/-- Recorded mask-bit vector for branch `b` (`false ↦ val0`, `true ↦ val1`). -/
@[expose] def StringOTSimState.val {N : ℕ} (s : StringOTSimState N) (b : Bool) : BitString N :=
  if b then s.val1 else s.val0

/-- Branch-`false` recorded mask vector projects `val0`. -/
@[simp, scoped grind =] theorem StringOTSimState.val_false {N : ℕ} (s : StringOTSimState N) :
    s.val false = s.val0 := rfl

/-- Branch-`true` recorded mask vector projects `val1`. -/
@[simp, scoped grind =] theorem StringOTSimState.val_true {N : ℕ} (s : StringOTSimState N) :
    s.val true = s.val1 := rfl

/-- Record revealed coordinate `idx` with value `bit` on branch `b`. -/
@[expose] def StringOTSimState.recordRev {N : ℕ} (s : StringOTSimState N) (b : Bool)
    (idx : Fin N) (bit : Bool) : StringOTSimState N :=
  if b then
    { s with rev1 := insert idx s.rev1, val1 := Function.update s.val1 idx bit }
  else
    { s with rev0 := insert idx s.rev0, val0 := Function.update s.val0 idx bit }

/-- `recordRev` inserts `idx` into the revealed set of branch `b`. -/
@[simp, scoped grind =] theorem StringOTSimState.recordRev_rev_self {N : ℕ}
    (s : StringOTSimState N) (b : Bool) (idx : Fin N) (bit : Bool) :
    (s.recordRev b idx bit).rev b = insert idx (s.rev b) := by
  cases b <;> rfl

/-- `recordRev` updates the recorded bit vector of branch `b` at `idx`. -/
@[simp, scoped grind =] theorem StringOTSimState.recordRev_val_self {N : ℕ}
    (s : StringOTSimState N) (b : Bool) (idx : Fin N) (bit : Bool) :
    (s.recordRev b idx bit).val b = Function.update (s.val b) idx bit := by
  cases b <;> rfl

/-- `recordRev` on branch `b` leaves the revealed set of branch `!b` unchanged. -/
@[simp, scoped grind =] theorem StringOTSimState.recordRev_rev_not {N : ℕ}
    (s : StringOTSimState N) (b : Bool) (idx : Fin N) (bit : Bool) :
    (s.recordRev b idx bit).rev (!b) = s.rev (!b) := by
  cases b <;> rfl

/-- `recordRev` on branch `b` leaves the recorded bit vector of branch `!b` unchanged. -/
@[simp, scoped grind =] theorem StringOTSimState.recordRev_val_not {N : ℕ}
    (s : StringOTSimState N) (b : Bool) (idx : Fin N) (bit : Bool) :
    (s.recordRev b idx bit).val (!b) = s.val (!b) := by
  cases b <;> rfl

/-- `recordRev` preserves the subroutine-state table `sub`. -/
@[simp, scoped grind =] theorem StringOTSimState.recordRev_sub {N : ℕ}
    (s : StringOTSimState N) (b : Bool) (idx : Fin N) (bit : Bool) :
    (s.recordRev b idx bit).sub = s.sub := by
  cases b <;> rfl

/-- `recordRev` preserves `sentCipher`. -/
@[simp, scoped grind =] theorem StringOTSimState.recordRev_sentCipher {N : ℕ}
    (s : StringOTSimState N) (b : Bool) (idx : Fin N) (bit : Bool) :
    (s.recordRev b idx bit).sentCipher = s.sentCipher := by
  cases b <;> rfl

/-- `recordRev` preserves `extracted`. -/
@[simp, scoped grind =] theorem StringOTSimState.recordRev_extracted {N : ℕ}
    (s : StringOTSimState N) (b : Bool) (idx : Fin N) (bit : Bool) :
    (s.recordRev b idx bit).extracted = s.extracted := by
  cases b <;> rfl

/-- Whether all `N` dynamic `fot Bool` sessions `0, …, N - 1` have been delivered. -/
@[expose] def StringOTSimState.allDelivered {N : ℕ} (s : StringOTSimState N) : Bool :=
  (List.finRange N).all fun i => (s.sub i.val).delivered

/-- `s.allDelivered = true` iff every session `i : Fin N` has been delivered. -/
theorem allDelivered_eq_true_iff {N : ℕ} (s : StringOTSimState N) :
    s.allDelivered = true ↔ ∀ i : Fin N, (s.sub i.val).delivered = true := by
  simp [StringOTSimState.allDelivered, List.all_eq_true]

/-- Extract the corrupted sender's effective string pair `(m₀, m₁)` from wire ciphertext `c` and
recorded bit-OT inputs in `s.sub`. -/
@[expose] def StringOTSimState.extractMsgs {N : ℕ} (s : StringOTSimState N) (l M : ℕ)
    (c : StringOTCipher) : OTMessages (List Bool) :=
  let r0 := List.ofFn fun i : Fin N => ((s.sub i.val).senderMsgs.map (·.m₀)).getD false
  let r1 := List.ofFn fun i : Fin N => ((s.sub i.val).senderMsgs.map (·.m₁)).getD false
  ⟨maskMsg false l M c.ct0 c.seed0 r0, maskMsg true l M c.ct1 c.seed1 r1⟩

/-- Extracted sender messages are already width-`l` normalized. -/
@[simp, scoped grind =] theorem fitOTMessages_extractMsgs {N : ℕ} (s : StringOTSimState N) (l M : ℕ)
    (c : StringOTCipher) :
    fitOTMessages l (s.extractMsgs l M c) = s.extractMsgs l M c :=
  fitOTMessages_eq (length_maskMsg false l M _ _ _) (length_maskMsg true l M _ _ _)

/-- Oracle specification for ideal-world backdoor and corrupted-party queries to `fotFixedLen`. -/
abbrev IdealNetSpec :=
  netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)

/-- Poll `fotFixedLen`'s backdoor status (`1` oracle call). -/
@[expose] def queryIdealStatus : ProbOracleComp IdealNetSpec OTStatus := do
  match ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .query) with
  | .inr (.status st) => return st
  | _ => return ⟨false, false, false, false⟩

/-- Submit choice `b`, deliver, and query `fotFixedLen` as corrupt receiver `1` (`3` calls). -/
@[expose] def extractIdealMsg (b : Bool) : ProbOracleComp IdealNetSpec (List Bool) := do
  let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inl (1, .choose b))
  let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
  match ← ProbOracleComp.query (spec := IdealNetSpec) (.inl (1, .query)) with
  | .inl (some (.delivered m)) => return m
  | _ => return []

private theorem queryIdealStatus_isQueryBounded :
    OracleComp.IsQueryBounded queryIdealStatus 1 :=
  (OracleComp.IsCostBounded.query _).bind_zero_right fun r => by
    rcases r with _ | (_ | _) <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem extractIdealMsg_isQueryBounded (b : Bool) :
    OracleComp.IsQueryBounded (extractIdealMsg b) 3 :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_zero_right fun r => by
        rcases r with (_ | (_ | _)) | _ <;> exact OracleComp.IsCostBounded.pure _ 0

/-- Post-seed branch of `simReadCipher` for a corrupted receiver (`C = {1}`, `≤ 5` calls). -/
@[expose] noncomputable def simReadCipherCorruptRecv (len : ℕ → ℕ) (κ : ℕ)
    (seed0 seed1 : List Bool) (s : StringOTSimState (stringOTCount len κ)) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
        StringOTSimState (stringOTCount len κ)) :=
  let l := len κ
  let M := stringOTHashInput len κ
  let A0 := branchMat false l M (block (ofList (l * M) seed0))
  let A1 := branchMat true l M (block (ofList (l * M) seed1))
  letI : Decidable (IsSurjOn A0 s.rev0) := Classical.propDecidable _
  letI : Decidable (IsSurjOn A1 s.rev1) := Classical.propDecidable _
  if IsSurjOn A0 s.rev0 ∧ IsSurjOn A1 s.rev1 then do
    let ct0 ← ProbOracleComp.sample (uniformBits l)
    let ct1 ← ProbOracleComp.sample (uniformBits l)
    let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
    return (.inr (.inl (.cipher (some c))),
      { s with sentCipher := some c, extracted := none })
  else if ¬ IsSurjOn A0 s.rev0 ∧ IsSurjOn A1 s.rev1 then do
    let m0 ← extractIdealMsg false
    let r0 ← ProbOracleComp.sample
      (ProbComp.sampleFinset (affSet s.rev0 s.val0) (affSet_nonempty _ _))
    let ct1 ← ProbOracleComp.sample (uniformBits l)
    let c : StringOTCipher :=
      { seed0, seed1, ct0 := maskMsg false l M m0 seed0 (List.ofFn r0), ct1 }
    return (.inr (.inl (.cipher (some c))),
      { s with sentCipher := some c, extracted := some (false, r0) })
  else if IsSurjOn A0 s.rev0 ∧ ¬ IsSurjOn A1 s.rev1 then do
    let m1 ← extractIdealMsg true
    let r1 ← ProbOracleComp.sample
      (ProbComp.sampleFinset (affSet s.rev1 s.val1) (affSet_nonempty _ _))
    let ct0 ← ProbOracleComp.sample (uniformBits l)
    let c : StringOTCipher :=
      { seed0, seed1, ct0, ct1 := maskMsg true l M m1 seed1 (List.ofFn r1) }
    return (.inr (.inl (.cipher (some c))),
      { s with sentCipher := some c, extracted := some (true, r1) })
  else do
    let ct0 ← ProbOracleComp.sample (uniformBits l)
    let ct1 ← ProbOracleComp.sample (uniformBits l)
    let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
    return (.inr (.inl (.cipher (some c))), { s with sentCipher := some c })

/-- Helper handling `readCipher` in `stringOTSim` (`≤ 8` calls): leaks `sentCipher` without
touching `recvCipher` or delivering `fotFixedLen`. -/
@[expose] noncomputable def simReadCipher (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : StringOTSimState (stringOTCount len κ)) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
        StringOTSimState (stringOTCount len κ)) :=
  let l := len κ
  let M := stringOTHashInput len κ
  if (0 : Fin 2) ∈ C || s.sentCipher.isSome then pure (.inr (.inl (.cipher none)), s)
  else do
    let st ← queryIdealStatus
    if !st.senderReady then return (.inr (.inl (.cipher none)), s)
    else do
      let seed0 ← ProbOracleComp.sample (uniformBits (l * M))
      let seed1 ← ProbOracleComp.sample (uniformBits (l * M))
      if (1 : Fin 2) ∉ C then do
        let ct0 ← ProbOracleComp.sample (uniformBits l)
        let ct1 ← ProbOracleComp.sample (uniformBits l)
        let c : StringOTCipher := { seed0, seed1, ct0, ct1 }
        return (.inr (.inl (.cipher (some c))), { s with sentCipher := some c })
      else
        simReadCipherCorruptRecv len κ seed0 seed1 s

/-- Helper handling `deliverCipher` in `stringOTSim` (`≤ 1` call): copies `sentCipher` into
`recvCipher` for honest `0, 1 ∉ C` and delivers `fotFixedLen` once all bit-OTs are ready. -/
@[expose] noncomputable def simDeliverCipher (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : StringOTSimState (stringOTCount len κ)) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
        StringOTSimState (stringOTCount len κ)) :=
  if (0 : Fin 2) ∉ C && (1 : Fin 2) ∉ C && !s.outerAborted && s.recvCipher.isNone then
    match s.sentCipher with
    | some c =>
      let s1 := { s with recvCipher := some c }
      if s1.allDelivered && !s1.idealDelivered && !s1.idealAborted then do
        let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
        return (.inr (.inl .ack), { s1 with idealDelivered := true })
      else pure (.inr (.inl .ack), s1)
    | none => pure (.inr (.inl .ack), s)
  else pure (.inr (.inl .ack), s)

/-- Helper handling `sub sid (.inr .deliver)` for `C = {1}` (`≤ 5` calls). -/
@[expose] noncomputable def simDeliverSubCorruptRecv (len : ℕ → ℕ) (κ : ℕ)
    (sid : ℕ) (hsid : sid < stringOTCount len κ)
    (s : StringOTSimState (stringOTCount len κ)) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
        StringOTSimState (stringOTCount len κ)) :=
  let l := len κ
  let M := stringOTHashInput len κ
  let idx : Fin (stringOTCount len κ) := ⟨sid, hsid⟩
  match (s.sub sid).receiverChoice with
  | none => pure (.inr (.inr (.inr .ack)), s)
  | some b => do
    let st ← queryIdealStatus
    if !st.senderReady then return (.inr (.inr (.inr .ack)), s)
    else
      let setBit (bit : Bool) (st0 : StringOTSimState (stringOTCount len κ)) :
          StringOTSimState (stringOTCount len κ) :=
        let st1 := st0.recordRev b idx bit
        let prev' : OTState Bool :=
          { st1.sub sid with senderMsgs := some ⟨bit, bit⟩, delivered := true }
        { st1 with sub := Function.update st1.sub sid prev' }
      match s.sentCipher with
      | none => do
        let bit ← ProbOracleComp.sample (ProbComp.uniform Bool)
        return (.inr (.inr (.inr .ack)), setBit bit s)
      | some c =>
        match s.extracted with
        | some (b0, r_ext) =>
          if b = b0 then
            return (.inr (.inr (.inr .ack)), setBit (r_ext idx) s)
          else do
            let bit ← ProbOracleComp.sample (ProbComp.uniform Bool)
            return (.inr (.inr (.inr .ack)), setBit bit s)
        | none =>
          let A := branchMat b l M (block (ofList (l * M) (c.seed b)))
          letI : Decidable (IsSurjOn A (insert idx (s.rev b))) := Classical.propDecidable _
          if IsSurjOn A (insert idx (s.rev b)) then do
            let bit ← ProbOracleComp.sample (ProbComp.uniform Bool)
            return (.inr (.inr (.inr .ack)), setBit bit s)
          else do
            let mb ← extractIdealMsg b
            let y := ofList l (c.ct b) + ofList l mb
            let F := fibSet A (s.rev b) (s.val b) y
            if hF : F.Nonempty then do
              let rb ← ProbOracleComp.sample (ProbComp.sampleFinset F hF)
              let s' := setBit (rb idx) s
              return (.inr (.inr (.inr .ack)), { s' with extracted := some (b, rb) })
            else
              return (.inr (.inr (.inr .ack)), s)

/-- Helper handling `sub sid (.inr .deliver)` for all `C` (`≤ 5` calls). -/
@[expose] noncomputable def simDeliverSub (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (s : StringOTSimState (stringOTCount len κ)) :
    ProbOracleComp IdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
        StringOTSimState (stringOTCount len κ)) :=
  let l := len κ
  let M := stringOTHashInput len κ
  let N := stringOTCount len κ
  let prev := s.sub sid
  if prev.delivered || prev.aborted then
    pure (.inr (.inr (.inr .ack)), s)
  else if hsid : sid < N then
    if (0 : Fin 2) ∈ C then
      if (1 : Fin 2) ∈ C then
        if prev.senderMsgs.isSome && prev.receiverChoice.isSome then
          pure (.inr (.inr (.inr .ack)),
            { s with sub := Function.update s.sub sid { prev with delivered := true } })
        else pure (.inr (.inr (.inr .ack)), s)
      else
        if prev.senderMsgs.isNone then pure (.inr (.inr (.inr .ack)), s)
        else do
          let st ← queryIdealStatus
          if !st.receiverReady then return (.inr (.inr (.inr .ack)), s)
          else
            let s1 := { s with sub := Function.update s.sub sid { prev with delivered := true } }
            if s1.allDelivered && !s1.outerAborted && !s1.idealDelivered && !s1.idealAborted then
              match s1.recvCipher with
              | some c => do
                let _ ← ProbOracleComp.query (spec := IdealNetSpec)
                  (.inl (0, .send (s1.extractMsgs l M c)))
                let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
                return (.inr (.inr (.inr .ack)), { s1 with idealDelivered := true })
              | none => return (.inr (.inr (.inr .ack)), s1)
            else return (.inr (.inr (.inr .ack)), s1)
    else
      if (1 : Fin 2) ∈ C then
        simDeliverSubCorruptRecv len κ sid hsid s
      else do
        let st ← queryIdealStatus
        if st.senderReady && st.receiverReady then
          let s1 := { s with sub := Function.update s.sub sid { prev with delivered := true } }
          if s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
              !s1.idealDelivered && !s1.idealAborted then do
            let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
            return (.inr (.inr (.inr .ack)), { s1 with idealDelivered := true })
          else return (.inr (.inr (.inr .ack)), s1)
        else return (.inr (.inr (.inr .ack)), s)
  else
    if (0 : Fin 2) ∈ C && (1 : Fin 2) ∈ C && prev.senderMsgs.isSome &&
        prev.receiverChoice.isSome then
      pure (.inr (.inr (.inr .ack)),
        { s with sub := Function.update s.sub sid { prev with delivered := true } })
    else pure (.inr (.inr (.inr .ack)), s)

private theorem isQueryBounded_uniformBits (m : ℕ) :
    OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := IdealNetSpec) (uniformBits m)) 1 :=
  Machine.isQueryBounded_sample (uniformBits_isQueryBounded m)

private theorem isQueryBounded_uniformBool :
    OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := IdealNetSpec) (ProbComp.uniform Bool)) 1 :=
  Machine.isQueryBounded_sample
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))

private theorem isQueryBounded_bind_sub {α β : Type} {p : ProbOracleComp IdealNetSpec α}
    {k : α → ProbOracleComp IdealNetSpec β} {n r : ℕ}
    (hp : OracleComp.IsQueryBounded p n) (hk : ∀ a, OracleComp.IsQueryBounded (k a) (r - n))
    (hle : n ≤ r := by omega) :
    OracleComp.IsQueryBounded (p >>= k) r :=
  (hp.bind hk).mono (by omega)

private theorem isQueryBounded_ite {α : Type} {c : Prop} {inst : Decidable c}
    {a b : ProbOracleComp IdealNetSpec α} {r : ℕ}
    (ha : OracleComp.IsQueryBounded a r) (hb : OracleComp.IsQueryBounded b r) :
    OracleComp.IsQueryBounded (@ite _ c inst a b) r := by
  split_ifs <;> assumption

private theorem isQueryBounded_dite {α : Type} {c : Prop} {inst : Decidable c}
    {a : c → ProbOracleComp IdealNetSpec α} {b : ¬ c → ProbOracleComp IdealNetSpec α} {r : ℕ}
    (ha : ∀ h, OracleComp.IsQueryBounded (a h) r) (hb : ∀ h, OracleComp.IsQueryBounded (b h) r) :
    OracleComp.IsQueryBounded (@dite _ c inst a b) r := by
  split_ifs with h
  · exact ha h
  · exact hb h

private theorem simReadCipher_isQueryBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : StringOTSimState (stringOTCount len κ)) :
    OracleComp.IsQueryBounded (simReadCipher len κ C s) 8 :=
  isQueryBounded_ite (OracleComp.IsCostBounded.pure _ _) <|
    isQueryBounded_bind_sub queryIdealStatus_isQueryBounded fun _ =>
      isQueryBounded_ite (OracleComp.IsCostBounded.pure _ _) <|
        isQueryBounded_bind_sub (isQueryBounded_uniformBits _) fun _ =>
          isQueryBounded_bind_sub (isQueryBounded_uniformBits _) fun _ =>
            isQueryBounded_ite
              (isQueryBounded_bind_sub (isQueryBounded_uniformBits _) fun _ =>
                (isQueryBounded_uniformBits _).bind_pure.mono (by omega)) <| by
              dsimp only [simReadCipherCorruptRecv]
              split_ifs
              all_goals first
                | exact isQueryBounded_bind_sub (isQueryBounded_uniformBits _) fun _ =>
                    (isQueryBounded_uniformBits _).bind_pure.mono (by omega)
                | exact isQueryBounded_bind_sub (extractIdealMsg_isQueryBounded _) fun _ =>
                    isQueryBounded_bind_sub (Machine.isQueryBounded_sample
                      (ProbComp.sampleFinset_isQueryBounded _ (affSet_nonempty _ _))) fun _ =>
                      (isQueryBounded_uniformBits _).bind_pure

private theorem simDeliverCipher_isQueryBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : StringOTSimState (stringOTCount len κ)) :
    OracleComp.IsQueryBounded (simDeliverCipher len κ C s) 8 := by
  dsimp only [simDeliverCipher]
  split_ifs
  · cases s.sentCipher with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some _ =>
      dsimp only
      split_ifs
      · exact (OracleComp.IsCostBounded.query _).bind_pure.mono (by omega)
      · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _

private theorem simDeliverSub_isQueryBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : ℕ) (s : StringOTSimState (stringOTCount len κ)) :
    OracleComp.IsQueryBounded (simDeliverSub len κ C sid s) 8 := by
  dsimp only [simDeliverSub, simDeliverSubCorruptRecv]
  rcases (s.sub sid).receiverChoice with _ | b <;>
    rcases s.recvCipher with _ | _ <;>
    rcases s.sentCipher with _ | _ <;>
    rcases s.extracted with _ | ⟨_, _⟩
  all_goals
    dsimp only
    repeat (first
      | exact OracleComp.IsCostBounded.pure _ _
      | refine isQueryBounded_ite ?_ ?_
      | refine isQueryBounded_dite (fun _ => ?_) (fun _ => ?_)
      | refine isQueryBounded_bind_sub queryIdealStatus_isQueryBounded fun _ => ?_
      | refine isQueryBounded_bind_sub isQueryBounded_uniformBool fun _ => ?_
      | refine isQueryBounded_bind_sub (extractIdealMsg_isQueryBounded _) fun _ => ?_
      | refine isQueryBounded_bind_sub (OracleComp.IsCostBounded.query _) fun _ => ?_
      | refine isQueryBounded_bind_sub (Machine.isQueryBounded_sample
          (ProbComp.sampleFinset_isQueryBounded _ _)) fun _ => ?_)

/-! ### Ideal-oracle evaluation helpers -/

/-- Ideal-world backdoor and corrupted-party oracle for `fotFixedLen len`. -/
@[expose] noncomputable def stringOTIdealOracle (len : ℕ → ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (s : FixedLenOTState) :
    PMF (IdealNetSpec q × FixedLenOTState) :=
  idealNetOracle (fotFixedLen len) C q s

/-- Backdoor query against `stringOTIdealOracle` runs `fotFixedLenBackdoor` purely. -/
@[simp, scoped grind =] theorem stringOTIdealOracle_inr (len : ℕ → ℕ) (C : Finset (Fin 2))
    (bq : OTBackdoor) (sF : FixedLenOTState) :
    stringOTIdealOracle len C (.inr bq) sF =
      PMF.pure (.inr (fotFixedLenBackdoor bq sF).1, (fotFixedLenBackdoor bq sF).2) := by
  rw [stringOTIdealOracle]
  exact (idealNetOracle_inr (fotFixedLen len) C bq sF).trans
    (by simp [fotFixedLen, StateT.run, ProbComp.eval_pure])

/-- Evaluating a single backdoor query against `stringOTIdealOracle` runs `fotFixedLenBackdoor`. -/
@[stringot_simps] theorem runWith_idealBackdoor (len : ℕ → ℕ) (C : Finset (Fin 2)) (bq : OTBackdoor)
    (sF : FixedLenOTState) :
    ProbOracleComp.runWith (stringOTIdealOracle len C)
      (ProbOracleComp.query (spec := IdealNetSpec) (.inr bq)) sF =
      PMF.pure (.inr (fotFixedLenBackdoor bq sF).1, (fotFixedLenBackdoor bq sF).2) := by
  simp [ProbOracleComp.runWith_query]

/-- Evaluating a corrupted-party input query against `stringOTIdealOracle` runs
`fotFixedLenInput`. -/
@[stringot_simps] theorem runWith_idealCorruptInput (len : ℕ → ℕ) {C : Finset (Fin 2)} {i : Fin 2}
    (hi : i ∈ C) (x : OTInput (List Bool)) (sF : FixedLenOTState) :
    ProbOracleComp.runWith (stringOTIdealOracle len C)
      (ProbOracleComp.query (spec := IdealNetSpec) (.inl (i, x))) sF =
      PMF.pure (.inl (fotFixedLenInput i x sF).1, (fotFixedLenInput i x sF).2) :=
  (ProbOracleComp.runWith_query _ _ _).trans <|
    (idealNetOracle_inl (fotFixedLen len) C i x sF).trans
      (by simp [hi, fotFixedLen, StateT.run, ProbComp.eval_pure])

/-- Evaluating `queryIdealStatus` against `stringOTIdealOracle` returns `sF.ot.status` purely. -/
@[stringot_simps] theorem runWith_queryIdealStatus (len : ℕ → ℕ) (C : Finset (Fin 2))
    (sF : FixedLenOTState) :
    ProbOracleComp.runWith (stringOTIdealOracle len C) queryIdealStatus sF =
      PMF.pure (sF.ot.status, sF) := by
  simp only [queryIdealStatus, stringot_simps, fotFixedLenBackdoor]

/-- Evaluating `extractIdealMsg b` for corrupted receiver `1 ∈ C` extracts `msgs.select b` and
marks `fotFixedLen` delivered. -/
theorem runWith_extractIdealMsg (len : ℕ → ℕ) {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C)
    (b : Bool) {sF : FixedLenOTState} {msgs : OTMessages (List Bool)}
    (hsm : sF.ot.senderMsgs = some msgs) (hrc : sF.ot.receiverChoice = none)
    (hab : sF.ot.aborted = false) :
    ProbOracleComp.runWith (stringOTIdealOracle len C) (extractIdealMsg b) sF =
      PMF.pure (msgs.select b,
        { sF with ot := { sF.ot with receiverChoice := some b, delivered := true } }) := by
  simp only [extractIdealMsg, stringot_simps, h1, fotFixedLenInput, fotFixedLenBackdoor,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hrc, Option.isNone_none, hsm, Option.isSome_some,
    hab, Bool.not_false, Bool.and_self, OTState.receiverOutput, Bool.false_eq_true]

end StringOT

/-- Constant-budget (`≤ 8` calls per activation) straight-line dummy-adversary simulator realizing
`fotFixedLen len` from `stringOTProtocol len`.

This simulator is `noncomputable` (sampling uniformly from finite linear fibers and testing
finite-dimensional surjectivity via `Classical.propDecidable`), matching this library's
call-bounded statistical UC model (`EmulatesWithin` / `Realizes`). -/
@[expose] noncomputable def stringOTSim (len : ℕ → ℕ) :
    Adversary 2
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) :=
  fun κ C =>
    let l := len κ
    let M := stringOTHashInput len κ
    let N := stringOTCount len κ
    { State := StringOTSimState N
      init := pure {}
      handle
        | .inl _ => fun s => pure (.inl none, s)
        | .inr (.outer .readCipher) => simReadCipher len κ C
        | .inr (.outer .deliverCipher) => simDeliverCipher len κ C
        | .inr (.outer (.corruptCipher c)) => fun s =>
          if (0 : Fin 2) ∈ C && (1 : Fin 2) ∉ C && !s.outerAborted && s.recvCipher.isNone then
            let s1 := { s with recvCipher := some c }
            if s1.allDelivered && !s1.idealDelivered && !s1.idealAborted then do
              let _ ← ProbOracleComp.query (spec := IdealNetSpec)
                (.inl (0, .send (s1.extractMsgs l M c)))
              let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .deliver)
              return (.inr (.inl .ack), { s1 with idealDelivered := true })
            else pure (.inr (.inl .ack), s1)
          else pure (.inr (.inl .ack), s)
        | .inr (.outer .abort) => fun s =>
          if (1 : Fin 2) ∈ C || s.outerAborted then pure (.inr (.inl .ack), s)
          else if s.allDelivered && s.recvCipher.isSome then pure (.inr (.inl .ack), s)
          else
            let s1 := { s with outerAborted := true }
            if !s1.idealDelivered && !s1.idealAborted then do
              let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .abort)
              return (.inr (.inl .ack), { s1 with idealAborted := true })
            else pure (.inr (.inl .ack), s1)
        | .inr (.sub sid (.inl (i, x))) => fun s =>
          if i ∈ C then
            let p := fotBoolInput i x (s.sub sid)
            pure (.inr (.inr (.inl p.1)), { s with sub := Function.update s.sub sid p.2 })
          else pure (.inr (.inr (.inl none)), s)
        | .inr (.sub sid (.inr .query)) => fun s =>
          if sid < N && ((0 : Fin 2) ∉ C || (1 : Fin 2) ∉ C) then do
            let st ← queryIdealStatus
            let base := (s.sub sid).status
            return (.inr (.inr (.inr (.status
              { base with
                senderReady := if (0 : Fin 2) ∉ C then st.senderReady else base.senderReady
                receiverReady :=
                  if (1 : Fin 2) ∉ C then st.receiverReady else base.receiverReady }))), s)
          else pure (.inr (.inr (.inr (.status (s.sub sid).status))), s)
        | .inr (.sub sid (.inr .abort)) => fun s =>
          let prev := s.sub sid
          if prev.delivered then pure (.inr (.inr (.inr .ack)), s)
          else
            let s1 := { s with sub := Function.update s.sub sid { prev with aborted := true } }
            if sid < N && (1 : Fin 2) ∉ C && !s1.idealDelivered && !s1.idealAborted then do
              let _ ← ProbOracleComp.query (spec := IdealNetSpec) (.inr .abort)
              return (.inr (.inr (.inr .ack)), { s1 with idealAborted := true })
            else pure (.inr (.inr (.inr .ack)), s1)
        | .inr (.sub sid (.inr .deliver)) => simDeliverSub len κ C sid }

/-- `stringOTSim len` makes at most `8` oracle calls and private samples per activation,
uniformly in `len`, `κ`, and `C`. -/
theorem stringOTSim_polyBounded (len : ℕ → ℕ) : (stringOTSim len).PolyBounded 8 := by
  intro κ C
  rw [Polynomial.eval_ofNat]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with _ | (⟨⟩ | ⟨⟩ | _ | ⟨⟩) | ⟨sid, _ | (⟨⟩ | ⟨⟩ | ⟨⟩)⟩
  all_goals first
    | exact simReadCipher_isQueryBounded len κ C s
    | exact simDeliverCipher_isQueryBounded len κ C s
    | exact simDeliverSub_isQueryBounded len κ C sid s
    | (dsimp only [stringOTSim, StateT.run]
       repeat (first
         | exact OracleComp.IsCostBounded.pure _ _
         | refine isQueryBounded_ite ?_ ?_
         | refine isQueryBounded_bind_sub queryIdealStatus_isQueryBounded fun _ => ?_
         | refine isQueryBounded_bind_sub (OracleComp.IsCostBounded.query _) fun _ => ?_))

namespace StringOT

/-- Initial state distribution of `stringOTRealEager len κ C`. -/
theorem eval_init_stringOTRealEager (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTRealEager len κ C).init.eval =
      PMF.pure (({} : StringOTState), fun _ : ℕ => ({} : OTState Bool)) :=
  ProbComp.eval_pure _

theorem eval_init_stringOTIdeal (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).init.eval =
      PMF.pure (({} : StringOTSimState (stringOTCount len κ)),
        ({ msgLen := len κ } : FixedLenOTState)) :=
  ProbComp.eval_pure _

/-- Combined query type of the string-OT dummy-adversary execution environment. -/
abbrev StringOTExecQ :=
  Fin 2 × OTInput (List Bool) ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ

/-- Oracle specification of the string-OT dummy-adversary execution environment. -/
abbrev StringOTExecSpec :=
  execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
    (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)

/-- One closed step of the eager real-world execution `stringOTRealEager len κ C`. -/
@[expose] noncomputable def realStep (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : StringOTExecQ)
    (s : StringOTState × (ℕ → OTState Bool)) :
    PMF (StringOTExecSpec q × (StringOTState × (ℕ → OTState Bool))) :=
  Machine.closeEval (((stringOTRealEager len κ C).handle q).run s)

/-- One closed step of the ideal-world execution `fotFixedLen len` with `stringOTSim len`. -/
@[expose] noncomputable def idealStep (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : StringOTExecQ)
    (s : StringOTSimState (stringOTCount len κ) × FixedLenOTState) :
    PMF (StringOTExecSpec q × (StringOTSimState (stringOTCount len κ) × FixedLenOTState)) :=
  Machine.closeEval
    (((execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).handle q).run s)

/-- Closed multi-step evaluation of a program under `stringOTRealEager` with concrete state type. -/
noncomputable def realRun (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp StringOTExecSpec α) (s : StringOTState × (ℕ → OTState Bool)) :
    PMF (α × (StringOTState × (ℕ → OTState Bool))) :=
  Machine.closeEval ((stringOTRealEager len κ C).runFrom prog s)

/-- Closed multi-step evaluation of a program under the ideal string-OT execution machine with
concrete state type. -/
noncomputable def idealRun (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp StringOTExecSpec α)
    (s : StringOTSimState (stringOTCount len κ) × FixedLenOTState) :
    PMF (α × (StringOTSimState (stringOTCount len κ) × FixedLenOTState)) :=
  Machine.closeEval
    ((execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).runFrom prog s)

/-- Running `stringOTRealEager` from its initial state evaluates `realRun` at
`({}, fun _ => {})`. -/
theorem eval_run_stringOTRealEager (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp StringOTExecSpec Bool) :
    ((stringOTRealEager len κ C).run prog).eval =
      (realRun len κ C prog ({}, fun _ => {})).map Prod.fst := by
  uc_norm [realRun, Machine.eval_run_eq_bind_closeEval, eval_init_stringOTRealEager]

/-- Running the ideal string-OT execution from its initial state evaluates `idealRun` at
`({}, { msgLen := len κ })`. -/
theorem eval_run_stringOTIdeal (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp StringOTExecSpec Bool) :
    ((execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).run prog).eval =
      (idealRun len κ C prog ({}, { msgLen := len κ })).map Prod.fst := by
  uc_norm [idealRun, Machine.eval_run_eq_bind_closeEval, eval_init_stringOTIdeal]

/-- Closed evaluation of `pure a` under `realRun`. -/
@[simp, scoped grind =] theorem realRun_pure {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (a : α) (s : StringOTState × (ℕ → OTState Bool)) :
    realRun len κ C (pure a) s = PMF.pure (a, s) := by
  uc_norm [realRun]

/-- Closed evaluation of a sequential bind under `realRun`. -/
theorem realRun_bind {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α β : Type}
    (p : ProbOracleComp StringOTExecSpec α) (cont : α → ProbOracleComp StringOTExecSpec β)
    (s : StringOTState × (ℕ → OTState Bool)) :
    realRun len κ C (p >>= cont) s =
      (realRun len κ C p s).bind fun y => realRun len κ C (cont y.1) y.2 := by
  uc_norm [realRun]

/-- Closed evaluation of a private sample followed by a continuation under `realRun`. -/
theorem realRun_sample_bind {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α β : Type}
    (p : ProbComp α) (cont : α → ProbOracleComp StringOTExecSpec β)
    (s : StringOTState × (ℕ → OTState Bool)) :
    realRun len κ C (ProbOracleComp.sample p >>= cont) s =
      p.eval.bind fun a => realRun len κ C (cont a) s := by
  uc_norm [realRun]

/-- Closed evaluation of a query followed by a continuation under `realRun`. -/
theorem realRun_query_bind {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (q : StringOTExecQ) (cont : StringOTExecSpec q → ProbOracleComp StringOTExecSpec α)
    (s : StringOTState × (ℕ → OTState Bool)) :
    realRun len κ C (ProbOracleComp.query q >>= cont) s =
      (realStep len κ C q s).bind fun y => realRun len κ C (cont y.1) y.2 := by
  uc_norm [realRun, realStep]

/-- Closed evaluation of `pure a` under `idealRun`. -/
@[simp, scoped grind =] theorem idealRun_pure {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (a : α) (s : StringOTSimState (stringOTCount len κ) × FixedLenOTState) :
    idealRun len κ C (pure a) s = PMF.pure (a, s) := by
  uc_norm [idealRun]

/-- Closed evaluation of a sequential bind under `idealRun`. -/
theorem idealRun_bind {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α β : Type}
    (p : ProbOracleComp StringOTExecSpec α) (cont : α → ProbOracleComp StringOTExecSpec β)
    (s : StringOTSimState (stringOTCount len κ) × FixedLenOTState) :
    idealRun len κ C (p >>= cont) s =
      (idealRun len κ C p s).bind fun y => idealRun len κ C (cont y.1) y.2 := by
  uc_norm [idealRun]

/-- Closed evaluation of a query followed by a continuation under `idealRun`. -/
theorem idealRun_query_bind {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (q : StringOTExecQ) (cont : StringOTExecSpec q → ProbOracleComp StringOTExecSpec α)
    (s : StringOTSimState (stringOTCount len κ) × FixedLenOTState) :
    idealRun len κ C (ProbOracleComp.query q >>= cont) s =
      (idealStep len κ C q s).bind fun y => idealRun len κ C (cont y.1) y.2 := by
  uc_norm [idealRun, idealStep]

theorem realStep_inl (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (x : OTInput (List Bool)) (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inl (i, x)) s =
      if i ∈ C then PMF.pure (none, s)
      else (Machine.closeEval ((eagerDynRouter C).runFrom
        (liftDynParty (((stringOTHybrid len κ C).handle (.inl (i, x))).run s.1)) s.2)).map
        fun ((r, sH'), sub') => (r, (sH', sub')) := by
  by_cases hi : i ∈ C
  · uc_norm [realStep, hi, corruptRouter_handle_inl_of_mem C _ hi x]
  · simp only [realStep, hi, ↓reduceIte, corruptRouter_handle_inl_of_notMem C _ hi x]
    exact Machine.closeEval_comp_handle (dynHybridWrap (stringOTHybrid len κ C))
      (eagerDynRouter C) (.inl (i, x)) s.1 s.2

theorem realStep_inr_inl (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (x : OTInput (List Bool)) (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inl (i, x))) s = PMF.pure (.inl none, s) := by
  by_cases hi : i ∈ C
  · let W := dynHybridWrap (NQ := RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (NR := RoutedNetR (OTOutput Bool) OTBackdoorReply) (stringOTHybrid len κ C)
    have h0 : (W.handle (.inl (i, x))).run s.1 = pure (none, (s.1 : W.State)) :=
      (congrArg liftDynParty (by
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
          simp [stringOTHybrid, hi, StateT.run])).trans (liftDynParty_pure _)
    refine (closeEval_corruptRouter_inr_inl_mem C (W.comp (eagerDynRouter C)) hi x s).trans
      ((congrArg (PMF.map _) (Machine.closeEval_comp_handle W (eagerDynRouter C) (.inl (i, x))
        s.1 s.2)).trans (by rw [h0]; uc_norm))
  · exact closeEval_corruptRouter_inr_inl_notMem _ _ hi _ _

theorem realStep_outer (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (nq : StringOTNetQ)
    (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inr (.outer nq))) s =
      (Machine.closeEval ((eagerDynRouter C).runFrom
        (liftDynParty (((stringOTHybrid len κ C).handle (.inr nq)).run s.1)) s.2)).map
        fun ((r, sH'), sub') => (.inr (.inl r), (sH', sub')) := by
  let W := dynHybridWrap (NQ := RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    (NR := RoutedNetR (OTOutput Bool) OTBackdoorReply) (stringOTHybrid len κ C)
  have hhandle : (W.handle (.inr (.outer nq))).run s.1 =
      (fun p => (Sum.inl p.1, p.2)) <$>
        liftDynParty (((stringOTHybrid len κ C).handle (.inr nq)).run s.1) :=
    (congrArg _ (StateT.run_map _ _ (s.1 : (stringOTHybrid len κ C).State))).trans
      (OracleComp.interpret_map _ _ _)
  refine (closeEval_corruptRouter_inr_inr C (W.comp (eagerDynRouter C)) (.outer nq) s).trans
    ((congrArg (PMF.map _) (Machine.closeEval_comp_handle W (eagerDynRouter C) (.inr (.outer nq))
      s.1 s.2)).trans ?_)
  change PMF.map _ (PMF.map _ (Machine.closeEval
    ((eagerDynRouter C).runFrom ((W.handle (.inr (.outer nq))).run s.1) s.2))) = _
  rw [hhandle]
  uc_norm

theorem realStep_sub (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor) (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inr (.sub sid sq))) s =
      let p := routedPure C fotBoolInput fotBoolBackdoor sq (s.2 sid)
      PMF.pure (.inr (.inr p.1), (s.1, Function.update s.2 sid p.2)) := by
  let W := dynHybridWrap (NQ := RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    (NR := RoutedNetR (OTOutput Bool) OTBackdoorReply) (stringOTHybrid len κ C)
  refine (closeEval_corruptRouter_inr_inr C (W.comp (eagerDynRouter C)) (.sub sid sq) s).trans
    ((congrArg (PMF.map _) (Machine.closeEval_comp_handle W (eagerDynRouter C)
      (.inr (.sub sid sq)) s.1 s.2)).trans ?_)
  change PMF.map _ (PMF.map _ (Machine.closeEval ((eagerDynRouter C).runFrom
    (ProbOracleComp.query (sid, Sum.inr sq) >>= fun r => pure (Sum.inr r, s.1)) s.2))) = _
  uc_norm [eagerDynRouter_handle_inr]

theorem idealStep_inr (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inr q) (sS, sF) =
      (ProbOracleComp.runWith (stringOTIdealOracle len C)
        ((stringOTSim len κ C).handle q sS) sF).map
        (fun ((r, sS'), sF') => (r, (sS', sF'))) :=
  closeEval_execMachine_ideal_inr (fotFixedLen len) (stringOTSim len) κ C q sS sF

theorem idealStep_inl_of_mem (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∈ C) (x : OTInput (List Bool))
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inl (i, x)) (sS, sF) = PMF.pure (none, (sS, sF)) :=
  closeEval_execMachine_ideal_inl_of_mem (fotFixedLen len) (stringOTSim len) κ hi x (sS, sF)

theorem idealStep_inl_of_notMem (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : OTInput (List Bool))
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inl (i, x)) (sS, sF) =
      let p := fotFixedLenInput i x sF
      PMF.pure (p.1, (sS, p.2)) :=
  (closeEval_execMachine_ideal_inl_of_notMem (fotFixedLen len) (stringOTSim len) κ hi x
    (sS, sF)).trans (by simp only [fotFixedLen, StateT.run, ProbComp.eval_pure, PMF.pure_map]; rfl)

private theorem eq_init_of_mem_support_stringOTIdeal {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s : (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).State}
    (hs : s ∈ (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).init.eval.support) :
    (s : StringOTSimState (stringOTCount len κ) × FixedLenOTState) =
      ({}, { msgLen := len κ }) :=
  (PMF.mem_support_pure_iff _ _).mp <| eval_init_stringOTIdeal len κ C ▸ hs

theorem eval_exec_stringOT_of_kernel (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (Inv : StringOTSimState (stringOTCount len κ) × FixedLenOTState → Prop)
    (μ : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool)))
    (hstep : ∀ q (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState),
      Inv (sS, sF) →
      (μ (sS, sF)).bind (fun t => realStep len κ C q t) =
      (idealStep len κ C q (sS, sF)).bind fun y => (μ y.2).map fun t => (y.1, t))
    (hkeep : ∀ q (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState),
      Inv (sS, sF) → ∀ y ∈ (idealStep len κ C q (sS, sF)).support, Inv y.2)
    (hinit : PMF.pure (({} : StringOTState), fun _ : ℕ => ({} : OTState Bool)) =
      μ ({}, { msgLen := len κ }))
    (hinitInv : Inv ({}, { msgLen := len κ }))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval := by
  rw [exec_dummyAdversary, eval_run_corruptRouter_stringOTProtocol_eq_eager]
  exact Machine.eval_run_eq_of_kernel (stringOTRealEager len κ C)
    (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C) Inv μ
    (fun q s hs => hstep q s.1 s.2 hs) (fun q s hs y hy => hkeep q s.1 s.2 hs y hy)
    (by uc_norm [eval_init_stringOTRealEager, eval_init_stringOTIdeal, hinit])
    (fun _ hs => eq_init_of_mem_support_stringOTIdeal hs ▸ hinitInv) (Z κ z)

theorem closeTo_exec_stringOT_of_kernel (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (Inv : StringOTSimState (stringOTCount len κ) × FixedLenOTState → Prop)
    (μ : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool)))
    (budget : StringOTSimState (stringOTCount len κ) × FixedLenOTState → ENNReal)
    (δ : ENNReal)
    (hinit : PMF.pure (({} : StringOTState), fun _ : ℕ => ({} : OTState Bool)) =
      μ ({}, { msgLen := len κ }))
    (hinitInv : Inv ({}, { msgLen := len κ }) ∧ budget ({}, { msgLen := len κ }) ≤ δ)
    (hstep : ∀ q (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState)
      (k₁ : StringOTExecSpec q × (StringOTState × (ℕ → OTState Bool)) → PMF Bool)
      (k₂ : StringOTExecSpec q ×
        (StringOTSimState (stringOTCount len κ) × FixedLenOTState) → PMF Bool),
      Inv (sS, sF) →
      (∀ r (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState),
        Inv (sS', sF') →
        Cslib.Probability.CloseTo
          ((μ (sS', sF')).bind fun t => k₁ (r, t)) (k₂ (r, (sS', sF'))) (budget (sS', sF'))) →
      Cslib.Probability.CloseTo
        ((μ (sS, sF)).bind fun t => (realStep len κ C q t).bind k₁)
        ((idealStep len κ C q (sS, sF)).bind k₂)
        (budget (sS, sF)))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (z : List Bool) :
    Cslib.Probability.CloseTo
      (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval δ := by
  rw [exec_dummyAdversary, eval_run_corruptRouter_stringOTProtocol_eq_eager]
  exact Machine.closeTo_eval_run_of_kernel (stringOTRealEager len κ C)
    (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C) Inv μ budget δ (Z κ z)
    (by uc_norm [eval_init_stringOTRealEager, eval_init_stringOTIdeal, hinit])
    (fun _ hs => eq_init_of_mem_support_stringOTIdeal hs ▸ hinitInv)
    (fun q s k₁ k₂ hs hk => hstep q s.1 s.2 k₁ k₂ hs (fun r sS' sF' h => hk r (sS', sF') h))

/-! ### Shared `fot Bool` and honest-receiver polling helpers across corruption cases -/

/-- `fotBoolInput` never modifies the `delivered` flag. -/
@[simp, scoped grind =] theorem fotBoolInput_delivered (i : Fin 2) (x : OTInput Bool)
    (s : OTState Bool) :
    (fotBoolInput i x s).2.delivered = s.delivered := by
  fin_cases i <;> cases x <;> simp [fotBoolInput] <;> split_ifs <;> rfl

/-- `fotBoolInput` never modifies the `aborted` flag. -/
@[simp, scoped grind =] theorem fotBoolInput_aborted (i : Fin 2) (x : OTInput Bool)
    (s : OTState Bool) :
    (fotBoolInput i x s).2.aborted = s.aborted := by
  fin_cases i <;> cases x <;> simp [fotBoolInput] <;> split_ifs <;> rfl

/-- Party-`1` inputs to `fotBoolInput` leave `senderMsgs` unchanged. -/
@[simp, scoped grind =] theorem fotBoolInput_senderMsgs_of_one (x : OTInput Bool)
    (s : OTState Bool) :
    (fotBoolInput 1 x s).2.senderMsgs = s.senderMsgs := by
  cases x <;> simp [fotBoolInput]
  split_ifs <;> rfl

/-- Party-`0` inputs to `fotBoolInput` leave `receiverChoice` unchanged. -/
@[simp, scoped grind =] theorem fotBoolInput_receiverChoice_of_zero (x : OTInput Bool)
    (s : OTState Bool) :
    (fotBoolInput 0 x s).2.receiverChoice = s.receiverChoice := by
  cases x <;> simp [fotBoolInput]
  split_ifs <;> rfl

/-- Once `senderMsgs` is set, party-`0` inputs to `fotBoolInput` leave it unchanged. -/
@[scoped grind =] theorem fotBoolInput_senderMsgs_mono (x : OTInput Bool) {s : OTState Bool}
    (hs : s.senderMsgs.isSome = true) :
    (fotBoolInput 0 x s).2.senderMsgs = s.senderMsgs := by
  cases x <;> simp [fotBoolInput, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp hs]

/-- Once `receiverChoice` is set, party-`1` inputs to `fotBoolInput` leave it unchanged. -/
@[scoped grind =] theorem fotBoolInput_receiverChoice_mono (x : OTInput Bool) {s : OTState Bool}
    (hs : s.receiverChoice.isSome = true) :
    (fotBoolInput 1 x s).2.receiverChoice = s.receiverChoice := by
  cases x <;> simp [fotBoolInput, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp hs]

theorem realStep_sub_abort_noop (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    {s : StringOTState × (ℕ → OTState Bool)} (hdel : (s.2 sid).delivered = true) :
    realStep len κ C (.inr (.inr (.sub sid (.inr .abort)))) s =
      PMF.pure (.inr (.inr (.inr .ack)), s) := by
  rw [realStep_sub]
  simp only [routedPure_inr, fotBoolBackdoor, hdel, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Function.update_eq_self]

theorem realStep_sub_deliver_noop (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    {s : StringOTState × (ℕ → OTState Bool)}
    (h : ((s.2 sid).delivered || (s.2 sid).aborted) = true ∨
      (s.2 sid).senderMsgs.isSome = false ∨ (s.2 sid).receiverChoice.isSome = false) :
    realStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) s =
      PMF.pure (.inr (.inr (.inr .ack)), s) := by
  rw [realStep_sub]
  simp only [routedPure_inr, fotBoolBackdoor]
  split_ifs
  · exact congrArg PMF.pure <| Prod.ext rfl <| Prod.ext rfl <|
      Function.update_eq_self_iff.mpr (by
        rcases h' : s.2 sid with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> simp_all)
  · simp [Function.update_eq_self]

private theorem allDelivered_of_pollSubState_ready {N : ℕ} {sS : StringOTSimState N}
    {sub : ℕ → OTState Bool} {bits : List Bool}
    (hdelEq : ∀ i : Fin N, (sub i.val).delivered = (sS.sub i.val).delivered)
    (hp : pollSubState sub N = .ready bits) :
    sS.allDelivered = true :=
  (allDelivered_eq_true_iff sS).mpr fun i => by_contra fun hnd => by
    have hnoAb : ∀ j < N, (sub j).aborted = false := fun j hj => by_contra fun ha =>
      absurd (hp.symm.trans (pollSubState_eq_aborted_iff.mpr
        ⟨j, hj, Bool.eq_true_of_not_eq_false ha⟩)) (by simp)
    exact absurd (hp.symm.trans (pollSubState_eq_pending hnoAb
      ⟨i.val, i.isLt, by simp [hdelEq i, hnd]⟩)) (by simp)

theorem receiver_query_of_sub_eq {l M : ℕ} {sS : StringOTSimState (2 * l + M)}
    {sF : FixedLenOTState} {sub : ℕ → OTState Bool}
    (hdelEq : ∀ i : Fin (2 * l + M), (sub i.val).delivered = (sS.sub i.val).delivered)
    (habEq : ∀ i : Fin (2 * l + M), (sub i.val).aborted = (sS.sub i.val).aborted)
    (hidealDel : sF.ot.delivered = sS.idealDelivered)
    (hidealAb : sF.ot.aborted = sS.idealAborted)
    (habIff : sS.idealAborted = true ↔
      sS.outerAborted = true ∨ ∃ i : Fin (2 * l + M), (sS.sub i.val).aborted = true)
    (hdelIff : sS.idealDelivered = true → sS.allDelivered = true)
    (hready : sS.idealAborted = false → sS.outerAborted = false → sS.allDelivered = true →
      (∀ i : Fin (2 * l + M), (sS.sub i.val).aborted = false) →
      (match pollSubState sub (2 * l + M) with
        | .aborted => some .aborted
        | .pending => none
        | .ready bits =>
          match sF.ot.receiverChoice, sS.recvCipher with
          | some b, some c => some (.delivered (maskMsg b l M (c.ct b) (c.seed b) bits))
          | _, _ => none) = sF.ot.receiverOutput) :
    (if sS.outerAborted then some .aborted
     else match pollSubState sub (2 * l + M) with
       | .aborted => some .aborted
       | .pending => none
       | .ready bits =>
         match sF.ot.receiverChoice, sS.recvCipher with
         | some b, some c => some (.delivered (maskMsg b l M (c.ct b) (c.seed b) bits))
         | _, _ => none) = sF.ot.receiverOutput := by
  by_cases hab : sS.idealAborted = true
  · rcases habIff.mp hab with ho | ⟨i, hi⟩
    · simp [OTState.receiverOutput, hidealAb, hab, ho]
    · by_cases ho : sS.outerAborted = true <;> simp [OTState.receiverOutput, hidealAb, hab, ho,
        pollSubState_eq_aborted_iff.mpr ⟨i.val, i.isLt, by rw [habEq i, hi]⟩]
  · have hnoOut : sS.outerAborted = false := by grind
    have hnoSub (i : Fin (2 * l + M)) : (sS.sub i.val).aborted = false := by grind
    by_cases hdel : sS.allDelivered = true
    · simpa [hnoOut] using hready (by grind) hnoOut hdel hnoSub
    · obtain ⟨i, hi⟩ : ∃ i : Fin (2 * l + M), (sS.sub i.val).delivered = false := by
        by_contra! hall
        exact hdel ((allDelivered_eq_true_iff sS).mpr fun j => by grind)
      simp [hnoOut, pollSubState_eq_pending (fun j hj => (habEq ⟨j, hj⟩).trans (hnoSub ⟨j, hj⟩))
          ⟨i.val, i.isLt, (hdelEq i).trans hi⟩, OTState.receiverOutput, hidealAb, hidealDel,
        show sS.idealAborted = false by grind, show sS.idealDelivered = false by grind]

theorem uniformOfFinset_affSet_empty {N : ℕ} (v : BitString N) :
    Probability.PMF.uniformOfFinset (affSet ∅ v) (affSet_nonempty _ _) =
      Probability.PMF.uniformOfFintype (BitString N) := by
  ext r
  simp [affSet_empty, Probability.PMF.uniformOfFinset_apply,
    Probability.PMF.uniformOfFintype_apply]

theorem uniform_mask_disintegrate_pair {l M : ℕ}
    {S0 S1 : Finset (Fin (2 * l + M))} {k0 k1 : BitString (2 * l + M)}
    (m0 m1 seed0 seed1 : List Bool)
    (hs0 : IsSurjOn (branchMat false l M (block (ofList (l * M) seed0))) S0)
    (hs1 : IsSurjOn (branchMat true l M (block (ofList (l * M) seed1))) S1)
    {β : Type} (f : List Bool → List Bool → BitString (2 * l + M) → BitString (2 * l + M) → PMF β) :
    ((Probability.PMF.uniformOfFinset (affSet S0 k0) (affSet_nonempty _ _)).bind fun r0 =>
      (Probability.PMF.uniformOfFinset (affSet S1 k1) (affSet_nonempty _ _)).bind fun r1 =>
        f (maskMsg false l M m0 seed0 (List.ofFn r0))
          (maskMsg true l M m1 seed1 (List.ofFn r1)) r0 r1) =
      (uniformList l).bind fun ct0 => (uniformList l).bind fun ct1 =>
        (Probability.PMF.uniformOfFinset
            (fibSet (branchMat false l M (block (ofList (l * M) seed0)))
              S0 k0 (ofList l ct0 + ofList l m0)) (fibSet_nonempty hs0 _ _)).bind fun r0 =>
          (Probability.PMF.uniformOfFinset
              (fibSet (branchMat true l M (block (ofList (l * M) seed1)))
                S1 k1 (ofList l ct1 + ofList l m1)) (fibSet_nonempty hs1 _ _)).bind fun r1 =>
            f ct0 ct1 r0 r1 := by
  rw [uniform_mask_disintegrate (l := l) (M := M) false m0 seed0 (k := k0) hs0
    (f := fun ct0 r0 => (Probability.PMF.uniformOfFinset (affSet S1 k1) (affSet_nonempty _ _)).bind
      fun r1 => f ct0 (maskMsg true l M m1 seed1 (List.ofFn r1)) r0 r1)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ct0 _ => ?_
  rw [_root_.PMF.bind_comm (Probability.PMF.uniformOfFinset _ _),
    uniform_mask_disintegrate (l := l) (M := M) true m1 seed1 (k := k1) hs1
      (f := fun ct1 r1 => (Probability.PMF.uniformOfFinset _ _).bind fun r0 => f ct0 ct1 r0 r1)]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun ct1 _ =>
    _root_.PMF.bind_comm (Probability.PMF.uniformOfFinset _ _) _ _

/-- Real-world step of `stringOTRealEager` on honest sender `0`'s first `.send` input. -/
theorem realStep_party0_send_of_none (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (msgs : OTMessages (List Bool))
    {s : StringOTState × (ℕ → OTState Bool)} (hsm : s.1.sender.msgs = none) :
    realStep len κ C (.inl (0, .send msgs)) s =
      (Probability.PMF.uniformOfFintype (BitString (stringOTCount len κ))).bind fun r0 =>
      (Probability.PMF.uniformOfFintype (BitString (stringOTCount len κ))).map fun r1 =>
        (none, ({ s.1 with
          sender := { s.1.sender with
            msgs := some (fitOTMessages (len κ) msgs)
            masks := some (List.ofFn r0, List.ofFn r1) } },
          sendSubState (List.ofFn r0) (List.ofFn r1) (stringOTCount len κ) s.2)) := by
  rw [realStep_inl]
  simp only [h0, ↓reduceIte, stringOTHybrid, StateT.run, hsm,
    closeEval_runFrom_liftDynParty_sample_bind, eval_uniformBits, PMF.map_bind, uniformList,
    PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
  rw [PMF.map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => by
    uc_norm [stringot_simps, runFrom_eagerDynRouter_sendBitOTLoop h0]

theorem realStep_party1_send (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (msgs : OTMessages (List Bool))
    (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inl (1, .send msgs)) s = PMF.pure (none, s) := by
  rw [realStep_inl]
  uc_norm [h1, ↓reduceIte, stringOTHybrid, show (1 : Fin 2) ≠ 0 by decide, StateT.run,
    stringot_simps]

theorem realStep_party1_choose_of_none (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (b : Bool) {s : StringOTState × (ℕ → OTState Bool)}
    (hrc : s.1.receiver.choice.isNone = true) :
    realStep len κ C (.inl (1, .choose b)) s =
      PMF.pure (none,
        ({ s.1 with receiver := { s.1.receiver with choice := some b } },
          chooseSubState b (stringOTCount len κ) s.2)) := by
  rw [realStep_inl]
  simp only [h1, ↓reduceIte, stringOTHybrid, show (1 : Fin 2) ≠ 0 by decide, StateT.run, hrc]
  uc_norm [stringot_simps, runFrom_eagerDynRouter_chooseBitOTLoop h1 b]

theorem realStep_party1_choose_of_some (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (b : Bool) {s : StringOTState × (ℕ → OTState Bool)}
    (hrc : s.1.receiver.choice.isNone = false) :
    realStep len κ C (.inl (1, .choose b)) s = PMF.pure (none, s) := by
  rw [realStep_inl]
  uc_norm [h1, ↓reduceIte, stringOTHybrid, show (1 : Fin 2) ≠ 0 by decide, StateT.run, hrc,
    Bool.false_eq_true, stringot_simps]

theorem realStep_party1_query (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inl (1, .query)) s =
      PMF.pure
        (if s.1.receiver.aborted then some .aborted
         else match pollSubState s.2 (stringOTCount len κ) with
           | .aborted => some .aborted
           | .pending => none
           | .ready bits =>
             match s.1.receiver.choice, s.1.receiver.recvCipher with
             | some b, some c =>
               some (.delivered (maskMsg b (len κ) (stringOTHashInput len κ)
                 (c.ct b) (c.seed b) bits))
             | _, _ => none,
         s) := by
  rw [realStep_inl]
  simp only [h1, ↓reduceIte, stringOTHybrid, show (1 : Fin 2) ≠ 0 by decide, StateT.run]
  split_ifs
  · uc_norm [stringot_simps]
  · uc_norm [stringot_simps, runFrom_eagerDynRouter_pollBitOTLoop h1]
    cases pollSubState s.2 (stringOTCount len κ) with
    | aborted | pending => uc_norm [stringot_simps]
    | ready _ => cases s.1.receiver.choice <;> cases s.1.receiver.recvCipher <;>
        uc_norm [stringot_simps]

theorem realStep_outer_readCipher_noop (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {s : StringOTState × (ℕ → OTState Bool)}
    (h : ((0 : Fin 2) ∈ C || s.1.sender.sentCipher.isSome) = true ∨
      s.1.sender.msgs = none) :
    realStep len κ C (.inr (.inr (.outer .readCipher))) s =
      PMF.pure (.inr (.inl (.cipher none)), s) := by
  rw [realStep_outer]
  rcases h with h | h
  · uc_norm [stringOTHybrid, StateT.run, h, ↓reduceIte, stringot_simps]
  · simp only [stringOTHybrid, StateT.run, h]
    split_ifs <;> uc_norm [stringot_simps]

theorem realStep_outer_readCipher_active (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {s : StringOTState × (ℕ → OTState Bool)}
    {msgs : OTMessages (List Bool)} {r0 r1 : List Bool}
    (hsc : s.1.sender.sentCipher = none) (hsm : s.1.sender.msgs = some msgs)
    (hm : s.1.sender.masks = some (r0, r1)) :
    realStep len κ C (.inr (.inr (.outer .readCipher))) s =
      (uniformList (len κ * stringOTHashInput len κ)).bind fun seed0 =>
      (uniformList (len κ * stringOTHashInput len κ)).map fun seed1 =>
        let c : StringOTCipher :=
          { seed0, seed1
            ct0 := maskMsg false (len κ) (stringOTHashInput len κ) msgs.m₀ seed0 r0
            ct1 := maskMsg true (len κ) (stringOTHashInput len κ) msgs.m₁ seed1 r1 }
        (.inr (.inl (.cipher (some c))),
          ({ s.1 with sender := { s.1.sender with sentCipher := some c } }, s.2)) := by
  rw [realStep_outer]
  simp only [stringOTHybrid, StateT.run, h0, decide_false, hsc, Option.isSome_none, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, hsm, hm, closeEval_runFrom_liftDynParty_sample_bind,
    eval_uniformBits, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
  rw [PMF.map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => by uc_norm [stringot_simps]

/-- Real-world `deliverCipher` step on any eager state: copies `sender.sentCipher` into
`receiver.recvCipher` iff `(0 ∉ C && 1 ∉ C && !aborted && recvCipher.isNone)` and
`sentCipher = some c`. -/
theorem realStep_outer_deliverCipher_eq (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inr (.outer .deliverCipher))) s =
      PMF.pure (.inr (.inl .ack),
        if (0 : Fin 2) ∉ C && (1 : Fin 2) ∉ C && !s.1.receiver.aborted &&
            s.1.receiver.recvCipher.isNone then
          match s.1.sender.sentCipher with
          | some c => ({ s.1 with receiver := { s.1.receiver with recvCipher := some c } }, s.2)
          | none => s
        else s) := by
  rw [realStep_outer]
  simp only [stringOTHybrid, StateT.run]
  split_ifs
  · cases s.1.sender.sentCipher <;> uc_norm [stringot_simps]
  · uc_norm [stringot_simps]

theorem realStep_outer_corruptCipher_noop (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (c : StringOTCipher) (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inr (.outer (.corruptCipher c)))) s =
      PMF.pure (.inr (.inl .ack), s) := by
  rw [realStep_outer]
  uc_norm [stringOTHybrid, StateT.run, h0, decide_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, stringot_simps]

theorem realStep_outer_abort_noop (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {s : StringOTState × (ℕ → OTState Bool)}
    (h : ((1 : Fin 2) ∈ C || s.1.receiver.aborted) = true) :
    realStep len κ C (.inr (.inr (.outer .abort))) s = PMF.pure (.inr (.inl .ack), s) := by
  rw [realStep_outer]
  uc_norm [stringOTHybrid, StateT.run, h, ↓reduceIte, stringot_simps]

private theorem realStep_outer_abort_of_ready (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {s : StringOTState × (ℕ → OTState Bool)}
    (hnoOut : s.1.receiver.aborted = false) (hrcF : s.1.receiver.choice.isSome = true)
    (hrcS : s.1.receiver.recvCipher.isSome = true) {bits : List Bool}
    (hp : pollSubState s.2 (stringOTCount len κ) = .ready bits) :
    realStep len κ C (.inr (.inr (.outer .abort))) s = PMF.pure (.inr (.inl .ack), s) := by
  rw [realStep_outer]
  uc_norm [stringOTHybrid, StateT.run, h1, hnoOut, decide_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, hrcF, hrcS, Bool.and_self, stringot_simps,
    runFrom_eagerDynRouter_pollBitOTLoop h1, hp]

private theorem realStep_outer_abort_of_not_ready (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {s : StringOTState × (ℕ → OTState Bool)}
    (hnoOut : s.1.receiver.aborted = false)
    (hnot : ¬ (s.1.receiver.choice.isSome = true ∧ s.1.receiver.recvCipher.isSome = true ∧
      ∃ bits, pollSubState s.2 (stringOTCount len κ) = .ready bits)) :
    realStep len κ C (.inr (.inr (.outer .abort))) s =
      PMF.pure (.inr (.inl .ack),
        ({ s.1 with receiver := { s.1.receiver with aborted := true } }, s.2)) := by
  rw [realStep_outer]
  simp only [stringOTHybrid, StateT.run, h1, hnoOut, decide_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hcr : (s.1.receiver.choice.isSome && s.1.receiver.recvCipher.isSome) = true
  · uc_norm [hcr, ↓reduceIte, stringot_simps, runFrom_eagerDynRouter_pollBitOTLoop h1]
    cases hp : pollSubState s.2 (stringOTCount len κ) <;>
      first | grind | uc_norm [stringot_simps]
  · uc_norm [hcr, Bool.false_eq_true, ↓reduceIte, stringot_simps]

/-- Real-world sub-session party-input step is a no-op when `i ∉ C`. -/
theorem realStep_sub_in_of_notMem (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (sid : ℕ)
    {i : Fin 2} (hi : i ∉ C) (x : OTInput Bool) (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inr (.sub sid (.inl (i, x))))) s =
      PMF.pure (.inr (.inr (.inl none)), s) := by
  simp [realStep_sub, routedPure_inl, hi, Function.update_eq_self]

theorem realStep_sub_query_eq (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inr (.sub sid (.inr .query)))) s =
      PMF.pure (.inr (.inr (.inr (.status (s.2 sid).status))), s) := by
  simp [realStep_sub, routedPure_inr]

/-- Ideal-world corrupted-party outer-input step is a no-op returning `.inl none`. -/
theorem idealStep_inr_inl (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (x : OTInput (List Bool)) (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inr (.inl (i, x))) (sS, sF) = PMF.pure (.inl none, (sS, sF)) := by
  simp [idealStep_inr, stringOTSim, stringot_simps]

/-- Ideal-world `readCipher` step is a no-op when `0 ∈ C`, `sentCipher` is already set, or
ideal `senderMsgs` is `none`. -/
theorem idealStep_outer_readCipher_noop (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (h : ((0 : Fin 2) ∈ C || sS.sentCipher.isSome) = true ∨ sF.ot.senderMsgs = none) :
    idealStep len κ C (.inr (.inr (.outer .readCipher))) (sS, sF) =
      PMF.pure (.inr (.inl (.cipher none)), (sS, sF)) := by
  rw [idealStep_inr]
  rcases h with hguard | hsm
  · simp [stringOTSim, simReadCipher, hguard, stringot_simps]
  · simp only [stringOTSim, simReadCipher]
    split_ifs <;> simp [stringot_simps, OTState.status, hsm]

/-- Ideal-world `deliverCipher` step is a no-op when `0 ∈ C` or `1 ∈ C`. -/
private theorem idealStep_outer_deliverCipher_noop_of_mem (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inr (.inr (.outer .deliverCipher))) (sS, sF) =
      PMF.pure (.inr (.inl .ack), (sS, sF)) := by
  rcases hC with h | h <;> simp [idealStep_inr, stringOTSim, simDeliverCipher, h,
    stringot_simps]

/-- Ideal-world `corruptCipher` step is a no-op when sender `0` is honest (`0 ∉ C`). -/
theorem idealStep_outer_corruptCipher_noop (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (c : StringOTCipher)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inr (.inr (.outer (.corruptCipher c)))) (sS, sF) =
      PMF.pure (.inr (.inl .ack), (sS, sF)) := by
  simp [idealStep_inr, stringOTSim, h0, stringot_simps]

/-- Ideal-world outer `abort` step is a no-op when `1 ∈ C` or `outerAborted` is already `true`. -/
theorem idealStep_outer_abort_noop (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {sS : StringOTSimState (stringOTCount len κ)} (sF : FixedLenOTState)
    (h : ((1 : Fin 2) ∈ C || sS.outerAborted) = true) :
    idealStep len κ C (.inr (.inr (.outer .abort))) (sS, sF) =
      PMF.pure (.inr (.inl .ack), (sS, sF)) := by
  simp [idealStep_inr, stringOTSim, h, stringot_simps]

/-- Ideal-world sub-session party-input step is a no-op when `i ∉ C`. -/
theorem idealStep_sub_in_of_notMem (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (sid : ℕ)
    {i : Fin 2} (hi : i ∉ C) (x : OTInput Bool)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inr (.inr (.sub sid (.inl (i, x))))) (sS, sF) =
      PMF.pure (.inr (.inr (.inl none)), (sS, sF)) := by
  simp [idealStep_inr, stringOTSim, hi, stringot_simps]

/-- Ideal-world sub-session party-input step forwards to `fotBoolInput` when `i ∈ C`. -/
theorem idealStep_sub_in_of_mem (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (sid : ℕ)
    {i : Fin 2} (hi : i ∈ C) (x : OTInput Bool)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inr (.inr (.sub sid (.inl (i, x))))) (sS, sF) =
      let p := fotBoolInput i x (sS.sub sid)
      PMF.pure (.inr (.inr (.inl p.1)),
        ({ sS with sub := Function.update sS.sub sid p.2 }, sF)) := by
  simp [idealStep_inr, stringOTSim, hi, stringot_simps]

/-- Ideal-world sub-session status query for an active index `sid < stringOTCount len κ` when at
least one party is honest. -/
theorem idealStep_sub_query_of_lt (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (sid : ℕ)
    (hlt : sid < stringOTCount len κ) (hH : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∉ C)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inr (.inr (.sub sid (.inr .query)))) (sS, sF) =
      let base := (sS.sub sid).status
      PMF.pure (.inr (.inr (.inr (.status
        { base with
          senderReady := if (0 : Fin 2) ∉ C then sF.ot.senderMsgs.isSome else base.senderReady
          receiverReady :=
            if (1 : Fin 2) ∉ C then sF.ot.receiverChoice.isSome else base.receiverReady }))),
        (sS, sF)) := by
  rw [idealStep_inr]
  have hcond : (decide (sid < stringOTCount len κ) &&
      (decide ((0 : Fin 2) ∉ C) || decide ((1 : Fin 2) ∉ C))) = true := by
    rcases hH with h | h <;> simp [hlt, h]
  simp only [stringOTSim, hcond, ↓reduceIte, stringot_simps, OTState.status]

/-- Ideal-world sub-session status query for an out-of-range index `¬ sid < stringOTCount len κ`. -/
theorem idealStep_sub_query_of_ge (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (hge : ¬ sid < stringOTCount len κ)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) :
    idealStep len κ C (.inr (.inr (.sub sid (.inr .query)))) (sS, sF) =
      PMF.pure (.inr (.inr (.inr (.status (sS.sub sid).status))), (sS, sF)) := by
  simp [idealStep_inr, stringOTSim, hge, stringot_simps]

theorem idealStep_sub_abort_noop (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} (sF : FixedLenOTState)
    (hdel : (sS.sub sid).delivered = true) :
    idealStep len κ C (.inr (.inr (.sub sid (.inr .abort)))) (sS, sF) =
      PMF.pure (.inr (.inr (.inr .ack)), (sS, sF)) := by
  simp [idealStep_inr, stringOTSim, hdel, stringot_simps]

theorem idealStep_sub_deliver_noop_da (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    {sS : StringOTSimState (stringOTCount len κ)} (sF : FixedLenOTState)
    (hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true) :
    idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      PMF.pure (.inr (.inr (.inr .ack)), (sS, sF)) := by
  simp [idealStep_inr, stringOTSim, simDeliverSub, hda, stringot_simps]

private theorem idealStep_outer_abort_not_ready (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hguard : ((1 : Fin 2) ∈ C || sS.outerAborted) = false)
    (hready : (sS.allDelivered && sS.recvCipher.isSome) = false)
    (hnd : sS.idealDelivered = false)
    (hdelEq : sF.ot.delivered = sS.idealDelivered) (habEq : sF.ot.aborted = sS.idealAborted) :
    idealStep len κ C (.inr (.inr (.outer .abort))) (sS, sF) =
      PMF.pure (.inr (.inl .ack),
        ({ sS with outerAborted := true, idealAborted := true },
          { sF with ot := { sF.ot with aborted := true } })) := by
  rw [idealStep_inr]
  cases hab : sS.idealAborted
  · simp [stringOTSim, hguard, hready, hnd, hab, stringot_simps, fotFixedLenBackdoor, hdelEq]
  · simp only [stringOTSim, hguard, hready, Bool.false_eq_true, ↓reduceIte, hab, Bool.not_true,
      Bool.and_false, stringot_simps]
    cases sS
    rcases sF with ⟨_, ⟨_, _, _, _⟩⟩
    simp_all

/-- Single-step kernel intertwining and postcondition obligation for `stringOTProtocol`. -/
@[expose] def KernelStepProp (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool)))
    (Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop)
    (q : StringOTExecQ)
    (sS : StringOTSimState (stringOTCount len κ)) (sF : FixedLenOTState) : Prop :=
  (kernel (sS, sF)).bind (realStep len κ C q) =
    (idealStep len κ C q (sS, sF)).bind (fun (r, s') => (kernel s').map (r, ·)) ∧
  ∀ r sS' sF', (r, (sS', sF')) ∈ (idealStep len κ C q (sS, sF)).support → Post sS' sF'

/-- Discharge `KernelStepProp` when both ideal and real steps are deterministic with matching
output `r`, real state update `f`, and kernel pushforward `kernel (sS', sF') = (kernel _).map f`.
-/
private theorem kernelStep_of_pure {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : StringOTExecQ}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {P : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    (r : StringOTExecSpec q) {sS' : StringOTSimState (stringOTCount len κ)}
    {sF' : FixedLenOTState}
    (f : StringOTState × (ℕ → OTState Bool) → StringOTState × (ℕ → OTState Bool))
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : ∀ t ∈ (kernel (sS, sF)).support, realStep len κ C q t = PMF.pure (r, f t))
    (hmap : kernel (sS', sF') = (kernel (sS, sF)).map f)
    (hP' : P sS' sF') :
    KernelStepProp len κ C kernel P q sS sF :=
  ⟨by rw [hideal, PMF.pure_bind]
      dsimp only
      rw [hmap, PMF.map_comp, PMF.map]
      exact Probability.PMF.bind_congr_on_support _ _ _ hreal,
    fun _ _ _ hy => by supp_cases hy [hideal]; exact hP'⟩

/-- Discharge `KernelStepProp` for a no-op step returning `r` on both ideal and real sides. -/
private theorem kernelStep_noop {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : StringOTExecQ}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {P : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    (r : StringOTExecSpec q)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS, sF)))
    (hreal : ∀ t ∈ (kernel (sS, sF)).support, realStep len κ C q t = PMF.pure (r, t))
    (hP : P sS sF) :
    KernelStepProp len κ C kernel P q sS sF :=
  kernelStep_of_pure r _root_.id hideal hreal (PMF.map_id _).symm hP

theorem step_party0_of_kernel (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hml : sF.msgLen = len κ)
    (realState : StringOTSimState (stringOTCount len κ) → FixedLenOTState →
      Option (BitString (stringOTCount len κ) × BitString (stringOTCount len κ)) →
      StringOTState × (ℕ → OTState Bool))
    (maskLaw : OTMessages (List Bool) → StringOTSimState (stringOTCount len κ) →
      PMF (BitString (stringOTCount len κ) × BitString (stringOTCount len κ)))
    (kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool)))
    (P : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop)
    (hker : ∀ sF', kernel (sS, sF') = match sF'.ot.senderMsgs with
      | none => PMF.pure (realState sS sF' none)
      | some m => (maskLaw m sS).map fun p => realState sS sF' (some p))
    (hmsgs : ∀ om, (realState sS sF om).1.sender.msgs = sF.ot.senderMsgs)
    (hmaskNone : ∀ msgs, sF.ot.senderMsgs = none →
      maskLaw (fitOTMessages (len κ) msgs) sS =
        (Probability.PMF.uniformOfFintype (BitString (stringOTCount len κ))).bind fun r0 =>
          (Probability.PMF.uniformOfFintype (BitString (stringOTCount len κ))).map
            fun r1 => (r0, r1))
    (hupd : ∀ msgs (r0 r1 : BitString (stringOTCount len κ)), sF.ot.senderMsgs = none →
      let sF' : FixedLenOTState :=
        { sF with ot := { sF.ot with senderMsgs := some (fitOTMessages (len κ) msgs) } }
      ({ (realState sS sF none).1 with sender :=
          { (realState sS sF none).1.sender with
            msgs := some (fitOTMessages (len κ) msgs)
            masks := some (List.ofFn r0, List.ofFn r1) } },
        sendSubState (List.ofFn r0) (List.ofFn r1) (stringOTCount len κ)
          (realState sS sF none).2) =
        realState sS sF' (some (r0, r1)))
    (hP0 : P sS sF)
    (hP1 : ∀ msgs, sF.ot.senderMsgs = none →
      P sS { sF with ot := { sF.ot with senderMsgs := some (fitOTMessages (len κ) msgs) } }) :
    (kernel (sS, sF)).bind (realStep len κ C (.inl (0, x))) =
      (idealStep len κ C (.inl (0, x)) (sS, sF)).bind
        (fun (r, st') => (kernel st').map (r, ·)) ∧
    ∀ r sS' sF', (r, (sS', sF')) ∈ (idealStep len κ C (.inl (0, x)) (sS, sF)).support →
      P sS' sF' := by
  cases x with
  | choose _ | query =>
    exact kernelStep_noop none (by simp [idealStep_inl_of_notMem len κ h0, fotFixedLenInput])
      (fun _ _ => by rw [realStep_inl]; uc_norm [h0, ↓reduceIte, stringOTHybrid, StateT.run,
        stringot_simps]) hP0
  | send msgs =>
    cases hsm : sF.ot.senderMsgs with
    | some _ =>
      exact kernelStep_noop none (by simp [idealStep_inl_of_notMem len κ h0, fotFixedLenInput, hsm])
        (fun t ht => by
          supp_cases ht [hker sF, hsm]
          rw [realStep_inl]
          uc_norm [h0, ↓reduceIte, stringOTHybrid, StateT.run, (hmsgs (some _)).trans hsm,
            stringot_simps]) hP0
    | none =>
      have hideal : idealStep len κ C (.inl (0, .send msgs)) (sS, sF) = PMF.pure (none,
          (sS, { sF with ot := { sF.ot with senderMsgs := some (fitOTMessages (len κ) msgs) } })) :=
        by simp [idealStep_inl_of_notMem len κ h0, fotFixedLenInput, hsm, hml]
      refine ⟨?_, fun _ _ _ hy => by supp_cases hy [hideal]; exact hP1 msgs hsm⟩
      simp only [hideal, hker, hsm, PMF.map, stringot_simps,
        realStep_party0_send_of_none len κ h0 msgs ((hmsgs none).trans hsm), hmaskNone msgs hsm]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun r0 _ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun r1 _ =>
          congrArg (fun st => PMF.pure (none, st)) (hupd msgs r0 r1 hsm)

theorem honestRecv_abort_ready_iff {N : ℕ}
    {sS : StringOTSimState N} {sF : FixedLenOTState} {sub : ℕ → OTState Bool}
    (hsubDel : ∀ i : Fin N, (sub i.val).delivered = (sS.sub i.val).delivered)
    (hsubAb : ∀ i : Fin N, (sub i.val).aborted = (sS.sub i.val).aborted)
    (hready : sS.allDelivered = true →
      sF.ot.receiverChoice.isSome = true ∧
      ∃ bits : ℕ → Bool, ∀ i < N, (sub i).receiverOutput = some (.delivered (bits i))) :
    (sF.ot.receiverChoice.isSome = true ∧ sS.recvCipher.isSome = true ∧
        ∃ bits, pollSubState sub N = .ready bits) ↔
      (sS.allDelivered = true ∧ sS.recvCipher.isSome = true) :=
  let _ := hsubAb
  ⟨fun ⟨_, hrcS, _, hp⟩ => ⟨allDelivered_of_pollSubState_ready hsubDel hp, hrcS⟩,
   fun ⟨hall, hrcS⟩ => let ⟨hrcF, bits, hsubOut⟩ := hready hall
     ⟨hrcF, hrcS, List.ofFn fun i : Fin N => bits i.val, pollSubState_eq_ready hsubOut⟩⟩

theorem idealAborted_false_of_allDelivered_update {N : ℕ}
    {sS : StringOTSimState N} (sid : ℕ)
    (ho : sS.outerAborted = false) (hna : (sS.sub sid).aborted = false)
    (habIff : sS.idealAborted = true ↔
      sS.outerAborted = true ∨ ∃ j : Fin N, (sS.sub j.val).aborted = true)
    (hnotBoth : ∀ j : Fin N, ¬ ((sS.sub j.val).delivered = true ∧ (sS.sub j.val).aborted = true))
    (hall1 :
      ({ sS with
          sub := Function.update sS.sub sid { sS.sub sid with delivered := true } }).allDelivered =
        true) :
    sS.idealAborted = false :=
  Bool.eq_false_iff.mpr fun ha => (habIff.mp ha).elim (by simp [ho]) fun ⟨j, hj⟩ => by
    have hdj := (allDelivered_eq_true_iff _).mp hall1 j
    by_cases heq : j.val = sid
    · simp [heq, hna] at hj
    · update_simp at hdj; exact hnotBoth j ⟨hdj, hj⟩

theorem realStep_sub_backdoor_of_proj (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (bq : OTBackdoor) {s s' : StringOTState × (ℕ → OTState Bool)} {v : OTState Bool}
    (h1 : s'.1 = s.1)
    (hbq : fotBoolBackdoor bq (s.2 sid) = (.ack, v))
    (h2 : ∀ j, s'.2 j = Function.update s.2 sid v j) :
    realStep len κ C (.inr (.inr (.sub sid (.inr bq)))) s =
      PMF.pure (.inr (.inr (.inr .ack)), s') := by
  rw [realStep_sub, routedPure_inr, hbq]
  exact congrArg PMF.pure (Prod.ext rfl (Prod.ext h1.symm (funext fun j => (h2 j).symm)))

theorem step_honestRecv_outer_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool)))
    (P : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop)
    (hdelEq : sF.ot.delivered = sS.idealDelivered)
    (habEq : sF.ot.aborted = sS.idealAborted)
    (hdelIff : sS.idealDelivered = true → sS.allDelivered = true ∧ sS.recvCipher.isSome = true)
    (hrecvAb : ∀ t ∈ (kernel (sS, sF)).support, t.1.receiver.aborted = sS.outerAborted)
    (hreadyIff : ∀ t ∈ (kernel (sS, sF)).support,
      (t.1.receiver.choice.isSome = true ∧ t.1.receiver.recvCipher.isSome = true ∧
          ∃ bits, pollSubState t.2 (stringOTCount len κ) = .ready bits) ↔
        (sS.allDelivered = true ∧ sS.recvCipher.isSome = true))
    (hkerAb : kernel ({ sS with outerAborted := true, idealAborted := true },
        { sF with ot := { sF.ot with aborted := true } }) =
      (kernel (sS, sF)).map fun t =>
        ({ t.1 with receiver := { t.1.receiver with aborted := true } }, t.2))
    (hP0 : P sS sF)
    (hP1 : sS.idealDelivered = false →
      P { sS with outerAborted := true, idealAborted := true }
        { sF with ot := { sF.ot with aborted := true } }) :
    (kernel (sS, sF)).bind (realStep len κ C (.inr (.inr (.outer .abort)))) =
      (idealStep len κ C (.inr (.inr (.outer .abort))) (sS, sF)).bind
        (fun (r, st') => (kernel st').map (r, ·)) ∧
    ∀ r sS' sF', (r, (sS', sF')) ∈
        (idealStep len κ C (.inr (.inr (.outer .abort))) (sS, sF)).support →
      P sS' sF' := by
  by_cases ho : sS.outerAborted = true
  · exact kernelStep_noop (.inr (.inl .ack)) (idealStep_outer_abort_noop len κ C sF (by simp [ho]))
      (fun t ht => realStep_outer_abort_noop len κ C (by simp [hrecvAb t ht, ho])) hP0
  · have hnoOut : sS.outerAborted = false := by grind
    have hguard : ((1 : Fin 2) ∈ C || sS.outerAborted) = false := by simp [h1, hnoOut]
    by_cases hready : (sS.allDelivered && sS.recvCipher.isSome) = true
    · exact kernelStep_noop (.inr (.inl .ack))
        (by simp [idealStep_inr, stringOTSim, hguard, hready, stringot_simps])
        (fun t ht =>
          let ⟨hrcF, hrcS, _, hp⟩ := (hreadyIff t ht).mpr (Bool.and_eq_true _ _ |>.mp hready)
          realStep_outer_abort_of_ready len κ h1 ((hrecvAb t ht).trans hnoOut) hrcF hrcS hp) hP0
    · exact kernelStep_of_pure (.inr (.inl .ack))
        (fun t => ({ t.1 with receiver := { t.1.receiver with aborted := true } }, t.2))
        (idealStep_outer_abort_not_ready len κ hguard (by grind) (by grind) hdelEq habEq)
        (fun t ht => realStep_outer_abort_of_not_ready len κ h1 ((hrecvAb t ht).trans hnoOut)
          fun h => by grind [hreadyIff t ht])
        hkerAb (hP1 (by grind))

/-- Updating `sub` at `sid` with a value agreeing on projection `f` preserves `f (sub j)` for all
`j`. -/
theorem update_sub_field_eq {α : Type} (f : OTState Bool → α) (sub : ℕ → OTState Bool)
    (sid : ℕ) (v : OTState Bool) (hv : f v = f (sub sid)) (j : ℕ) :
    f (Function.update sub sid v j) = f (sub j) := by
  by_cases hj : j = sid
  · subst hj
    rw [Function.update_self, hv]
  · rw [Function.update_of_ne hj]

/-- Updating `s.sub` at `sid` without changing `.delivered` preserves `s.allDelivered`. -/
@[simp, scoped grind =] theorem allDelivered_update_of_delivered_eq {N : ℕ}
    (s : StringOTSimState N) (sid : ℕ) (v : OTState Bool)
    (hv : v.delivered = (s.sub sid).delivered) :
    ({ s with sub := Function.update s.sub sid v }).allDelivered = s.allDelivered :=
  congrArg (List.all (List.finRange N)) <|
    funext fun i => update_sub_field_eq OTState.delivered s.sub sid v hv i.val

theorem idealStep_sub_abort_trig (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sid : ℕ) (hlt : sid < stringOTCount len κ)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hnd : (sS.sub sid).delivered = false) (hdelEq : sF.ot.delivered = sS.idealDelivered)
    (hnotDel : sS.idealDelivered = false) (habF : sS.idealAborted = false) :
    idealStep len κ C (.inr (.inr (.sub sid (.inr .abort)))) (sS, sF) =
      PMF.pure (.inr (.inr (.inr .ack)),
        ({ sS with
            sub := Function.update sS.sub sid { sS.sub sid with aborted := true }
            idealAborted := true },
          { sF with ot := { sF.ot with aborted := true } })) := by
  rw [idealStep_inr]
  simp [stringOTSim, hnd, hlt, h1, hnotDel, habF, stringot_simps, fotFixedLenBackdoor, hdelEq]

/-! ### Unified coupled real state, kernels, and shared step lemmas across corruption cases -/

/-- Real-world eager state coupled to ideal `(sS, sF)` and optional honest-sender mask pair
`masks` under static corruption set `C`. Unifies `C = ∅`, `{0}`, `{1}`, and `{0, 1}`. -/
@[expose] def coupledRealState {N : ℕ} (C : Finset (Fin 2))
    (sS : StringOTSimState N) (sF : FixedLenOTState)
    (masks : Option (BitString N × BitString N)) :
    StringOTState × (ℕ → OTState Bool) :=
  ({ sender := if (0 : Fin 2) ∉ C then
        { msgs := sF.ot.senderMsgs
          masks := masks.map fun p => (List.ofFn p.1, List.ofFn p.2)
          sentCipher := sS.sentCipher }
      else {}
     receiver := if (1 : Fin 2) ∉ C then
        { choice := sF.ot.receiverChoice
          recvCipher := sS.recvCipher
          aborted := sS.outerAborted }
      else {} },
   fun sid =>
     if h : sid < N then
       { sS.sub sid with
         senderMsgs := if (0 : Fin 2) ∉ C then
           masks.map fun p => ⟨p.1 ⟨sid, h⟩, p.2 ⟨sid, h⟩⟩
           else (sS.sub sid).senderMsgs
         receiverChoice := if (1 : Fin 2) ∉ C then
           sF.ot.receiverChoice
           else (sS.sub sid).receiverChoice }
     else sS.sub sid)

/-- Sub-session `delivered` flag in `coupledRealState` always matches `sS.sub sid`. -/
@[simp] theorem coupledRealState_sub_delivered {N : ℕ} (C : Finset (Fin 2))
    (sS : StringOTSimState N) (sF : FixedLenOTState)
    (om : Option (BitString N × BitString N)) (sid : ℕ) :
    ((coupledRealState C sS sF om).2 sid).delivered = (sS.sub sid).delivered := by
  by_cases h : sid < N <;> simp [coupledRealState, h]

/-- Sub-session `aborted` flag in `coupledRealState` always matches `sS.sub sid`. -/
@[simp] theorem coupledRealState_sub_aborted {N : ℕ} (C : Finset (Fin 2))
    (sS : StringOTSimState N) (sF : FixedLenOTState)
    (om : Option (BitString N × BitString N)) (sid : ℕ) :
    ((coupledRealState C sS sF om).2 sid).aborted = (sS.sub sid).aborted := by
  by_cases h : sid < N <;> simp [coupledRealState, h]

/-- Initial coupled state equals the eager real machine's initial state `({}, fun _ => {})`. -/
theorem coupledRealState_init (N : ℕ) (C : Finset (Fin 2)) (l : ℕ) :
    coupledRealState (N := N) C {} { msgLen := l } none = ({}, fun _ => {}) :=
  Prod.ext (by simp [coupledRealState]) (funext fun _ => by simp [coupledRealState])

/-- Honest sender `0`'s first `.send` updates `coupledRealState C sS sF none` into
`coupledRealState C sS sF' (some (r0, r1))`. -/
private theorem coupledRealState_sendSubState {N l : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (sS : StringOTSimState N) (sF : FixedLenOTState) (msgs : OTMessages (List Bool))
    (r0 r1 : BitString N) :
    let sF' : FixedLenOTState :=
      { sF with ot := { sF.ot with senderMsgs := some (fitOTMessages l msgs) } }
    ({ (coupledRealState C sS sF none).1 with sender :=
        { (coupledRealState C sS sF none).1.sender with
          msgs := some (fitOTMessages l msgs)
          masks := some (List.ofFn r0, List.ofFn r1) } },
      sendSubState (List.ofFn r0) (List.ofFn r1) N (coupledRealState C sS sF none).2) =
      coupledRealState C sS sF' (some (r0, r1)) := by
  refine Prod.ext (by simp [coupledRealState, h0]) (funext fun sid => ?_)
  by_cases hlt : sid < N <;>
    simp [coupledRealState, sendSubState, h0, hlt, List.getD_eq_getElem?_getD]

/-- Honest receiver `1`'s first `.choose b` updates `coupledRealState C sS sF om` into
`coupledRealState C sS sF' om`. -/
theorem coupledRealState_chooseSubState {N : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (sS : StringOTSimState N) (sF : FixedLenOTState)
    (om : Option (BitString N × BitString N)) (b : Bool)
    (hrc : sF.ot.receiverChoice.isNone = true) :
    let sF' : FixedLenOTState := { sF with ot := { sF.ot with receiverChoice := some b } }
    ({ (coupledRealState C sS sF om).1 with receiver :=
        { (coupledRealState C sS sF om).1.receiver with choice := some b } },
      chooseSubState b N (coupledRealState C sS sF om).2) =
      coupledRealState C sS sF' om := by
  refine Prod.ext (by simp [coupledRealState, h1]) (funext fun sid => ?_)
  by_cases hlt : sid < N <;> simp [coupledRealState, chooseSubState, h1, hlt, hrc]

/-- Updating `sS.sub sid` to aborted updates `(coupledRealState C sS sF om).2 sid` to aborted. -/
theorem coupledRealState_sub_abort {N : ℕ} (C : Finset (Fin 2)) (sid : ℕ) (idAb : Bool)
    {sS : StringOTSimState N} {sF sF' : FixedLenOTState}
    (om : Option (BitString N × BitString N))
    (hsm' : sF'.ot.senderMsgs = sF.ot.senderMsgs)
    (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice) :
    coupledRealState C
        { sS with
          sub := Function.update sS.sub sid { sS.sub sid with aborted := true }
          idealAborted := idAb } sF' om =
      ((coupledRealState C sS sF om).1,
        Function.update (coupledRealState C sS sF om).2 sid
          { (coupledRealState C sS sF om).2 sid with aborted := true }) :=
  Prod.ext (by simp [coupledRealState, hsm', hrc']) <| funext fun j => by
    by_cases hj : j = sid
    · subst hj; by_cases hlt : j < N <;> simp [coupledRealState, hlt, hrc']
    · by_cases hlt : j < N <;> simp [coupledRealState, hlt, hrc', Function.update_of_ne hj]

/-- Updating `sS.sub sid` to delivered updates `(coupledRealState C sS sF om).2 sid` to
delivered. -/
theorem coupledRealState_sub_deliver {N : ℕ} (C : Finset (Fin 2)) (sid : ℕ) (idDel : Bool)
    {sS : StringOTSimState N} {sF sF' : FixedLenOTState}
    (om : Option (BitString N × BitString N))
    (hsm' : (0 : Fin 2) ∉ C → sF'.ot.senderMsgs = sF.ot.senderMsgs)
    (hrc' : (1 : Fin 2) ∉ C → sF'.ot.receiverChoice = sF.ot.receiverChoice) :
    coupledRealState C
        { sS with
          sub := Function.update sS.sub sid { sS.sub sid with delivered := true }
          idealDelivered := idDel } sF' om =
      ((coupledRealState C sS sF om).1,
        Function.update (coupledRealState C sS sF om).2 sid
          { (coupledRealState C sS sF om).2 sid with delivered := true }) :=
  Prod.ext (by by_cases h0 : (0 : Fin 2) ∉ C <;> by_cases h1 : (1 : Fin 2) ∉ C <;>
      simp [coupledRealState, h0, h1, hsm', hrc']) <| funext fun j => by
    by_cases hlt : j < N <;> rcases eq_or_ne j sid with rfl | hj <;>
      by_cases h1 : (1 : Fin 2) ∉ C <;>
      simp [coupledRealState, Function.update_of_ne, *]

/-- Mask-sampling state kernel coupling ideal `(sS, sF)` to `coupledRealState C`. -/
@[expose] noncomputable def senderMaskKernel (C : Finset (Fin 2)) {N : ℕ}
    (maskLaw : OTMessages (List Bool) → StringOTSimState N → PMF (BitString N × BitString N))
    (s : StringOTSimState N × FixedLenOTState) :
    PMF (StringOTState × (ℕ → OTState Bool)) :=
  match s.2.ot.senderMsgs with
  | none => PMF.pure (coupledRealState C s.1 s.2 none)
  | some msgs => (maskLaw msgs s.1).map fun p => coupledRealState C s.1 s.2 (some p)

/-- Discharge `KernelStepProp` for `senderMaskKernel` when ideal and real steps are deterministic
and preserve `maskLaw`. -/
theorem kernelStep_senderMask_pure {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : StringOTExecQ}
    {maskLaw : OTMessages (List Bool) → StringOTSimState (stringOTCount len κ) →
      PMF (BitString (stringOTCount len κ) × BitString (stringOTCount len κ))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (r : StringOTExecSpec q) (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hnone : sF.ot.senderMsgs = none →
      realStep len κ C q (coupledRealState C sS sF none) =
        PMF.pure (r, coupledRealState C sS' sF' none))
    (hsome : ∀ msgs p, sF.ot.senderMsgs = some msgs → p ∈ (maskLaw msgs sS).support →
      realStep len κ C q (coupledRealState C sS sF (some p)) =
        PMF.pure (r, coupledRealState C sS' sF' (some p)))
    (hPost : Post sS' sF')
    (hsm : sF'.ot.senderMsgs = sF.ot.senderMsgs := by rfl)
    (hlaw : ∀ msgs, sF.ot.senderMsgs = some msgs → maskLaw msgs sS' = maskLaw msgs sS :=
      by exact fun _ _ => rfl) :
    KernelStepProp len κ C (senderMaskKernel C maskLaw) Post q sS sF := by
  refine ⟨?_, fun _ _ _ hy => by supp_cases hy [hideal]; exact hPost⟩
  rw [hideal, PMF.pure_bind]
  dsimp only [senderMaskKernel]
  rw [hsm]
  cases h : sF.ot.senderMsgs with
  | none => simpa [PMF.pure_bind, PMF.pure_map] using hnone h
  | some msgs =>
    dsimp only
    rw [hlaw msgs h, PMF.bind_map, PMF.map_comp]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun p hp => hsome msgs p h hp

/-- Variant of `kernelStep_senderMask_pure` when the real step holds uniformly for all `om`. -/
theorem kernelStep_senderMask_pure_all {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : StringOTExecQ}
    {maskLaw : OTMessages (List Bool) → StringOTSimState (stringOTCount len κ) →
      PMF (BitString (stringOTCount len κ) × BitString (stringOTCount len κ))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (r : StringOTExecSpec q) (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : ∀ om, realStep len κ C q (coupledRealState C sS sF om) =
      PMF.pure (r, coupledRealState C sS' sF' om))
    (hPost : Post sS' sF')
    (hsm : sF'.ot.senderMsgs = sF.ot.senderMsgs := by rfl)
    (hlaw : ∀ msgs, sF.ot.senderMsgs = some msgs → maskLaw msgs sS' = maskLaw msgs sS :=
      by exact fun _ _ => rfl) :
    KernelStepProp len κ C (senderMaskKernel C maskLaw) Post q sS sF :=
  kernelStep_senderMask_pure r sS' sF' hideal (fun _ => hreal none)
    (fun _ p _ _ => hreal (some p)) hPost hsm hlaw

/-- Discharge `KernelStepProp` for a deterministic kernel `fun s => PMF.pure (f s.1 s.2)`. -/
theorem kernelStep_det_pure {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : StringOTExecQ}
    {realOf : StringOTSimState (stringOTCount len κ) → FixedLenOTState →
      StringOTState × (ℕ → OTState Bool)}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (r : StringOTExecSpec q) (sS' : StringOTSimState (stringOTCount len κ)) (sF' : FixedLenOTState)
    (hideal : idealStep len κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : realStep len κ C q (realOf sS sF) = PMF.pure (r, realOf sS' sF'))
    (hPost : Post sS' sF') :
    KernelStepProp len κ C (fun s => PMF.pure (realOf s.1 s.2)) Post q sS sF := by
  refine ⟨by simp [hideal, hreal],
    fun _ _ _ hy => by supp_cases hy [hideal]; exact hPost⟩

/-- Lift an exact `KernelStepProp` step preserving `Inv` and not increasing `budget` into the
`CloseTo` continuation step obligation of `closeTo_exec_stringOT_of_kernel`. -/
theorem closeTo_step_of_kernelStep {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : StringOTExecQ} {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    {Inv : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {budget : StringOTSimState (stringOTCount len κ) × FixedLenOTState → ENNReal}
    {k₁ : StringOTExecSpec q × (StringOTState × (ℕ → OTState Bool)) → PMF Bool}
    {k₂ : StringOTExecSpec q ×
      (StringOTSimState (stringOTCount len κ) × FixedLenOTState) → PMF Bool}
    (hstep : KernelStepProp len κ C kernel
      (fun sS' sF' => Inv sS' sF' ∧ budget (sS', sF') ≤ budget (sS, sF)) q sS sF)
    (hk : ∀ r' sS' sF', Inv sS' sF' →
      Cslib.Probability.CloseTo
        ((kernel (sS', sF')).bind fun t => k₁ (r', t)) (k₂ (r', (sS', sF'))) (budget (sS', sF'))) :
    Cslib.Probability.CloseTo
      ((kernel (sS, sF)).bind fun t => (realStep len κ C q t).bind k₁)
      ((idealStep len κ C q (sS, sF)).bind k₂)
      (budget (sS, sF)) :=
  Machine.closeTo_step_of_exact (M₁ := stringOTRealEager len κ C)
    (M₂ := execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C)
    (Inv := fun s => Inv s.1 s.2) (μ := kernel) (budget := budget)
    hstep.1 (fun (_, (sS', sF')) hy => hstep.2 _ sS' sF' hy)
    (fun r' s'' h => hk r' s''.1 s''.2 h)

/-- Universal `KernelStepProp` discharge for adversary-routed outer party inputs (always no-op). -/
theorem step_inr_inl {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    (i : Fin 2) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hP : Post sS sF) :
    KernelStepProp len κ C kernel Post (.inr (.inl (i, x))) sS sF :=
  kernelStep_noop (.inl none) (idealStep_inr_inl len κ C i x sS sF)
    (fun t _ => realStep_inr_inl len κ C i x t) hP

/-- Universal `KernelStepProp` discharge for direct inputs to a corrupted party `i ∈ C`. -/
theorem step_inl_of_mem {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    {i : Fin 2} (hi : i ∈ C) (x : OTInput (List Bool))
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hP : Post sS sF) :
    KernelStepProp len κ C kernel Post (.inl (i, x)) sS sF :=
  kernelStep_noop none (idealStep_inl_of_mem len κ hi x sS sF)
    (fun _ _ => by simp [realStep_inl, hi]) hP

/-- Universal `KernelStepProp` discharge for `corruptCipher` when sender `0` is honest. -/
theorem step_outer_corruptCipher_noop {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    (h0 : (0 : Fin 2) ∉ C) (c : StringOTCipher)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hP : Post sS sF) :
    KernelStepProp len κ C kernel Post (.inr (.inr (.outer (.corruptCipher c)))) sS sF :=
  kernelStep_noop (.inr (.inl .ack)) (idealStep_outer_corruptCipher_noop len κ h0 c sS sF)
    (fun t _ => realStep_outer_corruptCipher_noop len κ h0 c t) hP

/-- Universal `KernelStepProp` discharge for outer `abort` when receiver `1` is corrupted. -/
theorem step_outer_abort_noop {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    (h1 : (1 : Fin 2) ∈ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hP : Post sS sF) :
    KernelStepProp len κ C kernel Post (.inr (.inr (.outer .abort))) sS sF :=
  kernelStep_noop (.inr (.inl .ack)) (idealStep_outer_abort_noop len κ C sF (by simp [h1]))
    (fun _ _ => realStep_outer_abort_noop len κ C (by simp [h1])) hP

/-- Universal `KernelStepProp` discharge for sub-session party input to an honest party `i ∉ C`. -/
theorem step_sub_in_of_notMem {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    (sid : ℕ) {i : Fin 2} (hi : i ∉ C) (x : OTInput Bool)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hP : Post sS sF) :
    KernelStepProp len κ C kernel Post (.inr (.inr (.sub sid (.inl (i, x))))) sS sF :=
  kernelStep_noop (.inr (.inr (.inl none))) (idealStep_sub_in_of_notMem len κ sid hi x sS sF)
    (fun t _ => realStep_sub_in_of_notMem len κ sid hi x t) hP

/-- Universal `KernelStepProp` discharge for `readCipher` when sender `0` is corrupted. -/
theorem step_outer_readCipher_noop_of_mem {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    (h0 : (0 : Fin 2) ∈ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hP : Post sS sF) :
    KernelStepProp len κ C kernel Post (.inr (.inr (.outer .readCipher))) sS sF :=
  kernelStep_noop (.inr (.inl (.cipher none)))
    (idealStep_outer_readCipher_noop len κ C (Or.inl (by simp [h0])))
    (fun _ _ => realStep_outer_readCipher_noop len κ C (Or.inl (by simp [h0]))) hP

/-- Universal `KernelStepProp` discharge for `deliverCipher` when `0 ∈ C` or `1 ∈ C`. -/
theorem step_outer_deliverCipher_noop_of_mem {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C)
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hP : Post sS sF) :
    KernelStepProp len κ C kernel Post (.inr (.inr (.outer .deliverCipher))) sS sF :=
  kernelStep_noop (.inr (.inl .ack))
    (idealStep_outer_deliverCipher_noop_of_mem len κ hC sS sF)
    (fun t _ => by rcases hC with h | h <;> simp [realStep_outer_deliverCipher_eq, h]) hP

/-- `KernelStepProp` discharge for `readCipher` under `senderMaskKernel` when `sentCipher` is
already set or `senderMsgs = none`. -/
theorem step_outer_readCipher_noop_senderMask {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C)
    {maskLaw : OTMessages (List Bool) → StringOTSimState (stringOTCount len κ) →
      PMF (BitString (stringOTCount len κ) × BitString (stringOTCount len κ))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (h : sS.sentCipher.isSome = true ∨ sF.ot.senderMsgs = none) (hP : Post sS sF) :
    KernelStepProp len κ C (senderMaskKernel C maskLaw) Post
      (.inr (.inr (.outer .readCipher))) sS sF :=
  h.elim
    (fun hsc => kernelStep_senderMask_pure_all (.inr (.inl (.cipher none))) sS sF
      (idealStep_outer_readCipher_noop len κ C (Or.inl (by simp [hsc])))
      (fun _ => realStep_outer_readCipher_noop len κ C
        (Or.inl (by simp [coupledRealState, h0, hsc]))) hP)
    (fun hsm => kernelStep_senderMask_pure (.inr (.inl (.cipher none))) sS sF
      (idealStep_outer_readCipher_noop len κ C (Or.inr hsm))
      (fun _ => realStep_outer_readCipher_noop len κ C
        (Or.inr (by simp [coupledRealState, h0, hsm])))
      (fun _ _ h' _ => by simp [hsm] at h') hP)

/-- Unified `KernelStepProp` discharge for sub-session status queries `.sub sid (.inr .query)`
across all corruption sets with at least one honest party (`0 ∉ C ∨ 1 ∉ C`). -/
theorem step_sub_query_of_coupled {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (hH : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∉ C)
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    (sid : ℕ) {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hsupp : ∀ t ∈ (kernel (sS, sF)).support,
      ∃ om, t = coupledRealState C sS sF om ∧
        ((0 : Fin 2) ∉ C → om.isSome = sF.ot.senderMsgs.isSome))
    (hP : Post sS sF) :
    KernelStepProp len κ C kernel Post (.inr (.inr (.sub sid (.inr .query)))) sS sF := by
  by_cases hlt : sid < stringOTCount len κ
  · exact kernelStep_noop _ (idealStep_sub_query_of_lt len κ sid hlt hH sS sF) (fun t ht => by
      obtain ⟨om, rfl, hom⟩ := hsupp t ht
      by_cases h0 : (0 : Fin 2) ∉ C <;> by_cases h1 : (1 : Fin 2) ∉ C <;>
        simp [realStep_sub_query_eq, coupledRealState, hlt, h0, h1, OTState.status, hom]) hP
  · exact kernelStep_noop _ (idealStep_sub_query_of_ge len κ C sid hlt sS sF) (fun t ht => by
      obtain ⟨_, rfl, _⟩ := hsupp t ht
      simp [realStep_sub_query_eq, coupledRealState, hlt]) hP

/-- Single-step real sub-session backdoor transition on `coupledRealState C` when `sS'.sub`
updates `sS.sub` at `sid` and untouched party components agree. -/
theorem realStep_coupled_sub_backdoor (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (bq : OTBackdoor) {sS sS' : StringOTSimState (stringOTCount len κ)}
    {sF sF' : FixedLenOTState}
    {om : Option (BitString (stringOTCount len κ) × BitString (stringOTCount len κ))}
    {v : OTState Bool}
    (hsub' : sS'.sub = Function.update sS.sub sid v)
    (h0eq : (0 : Fin 2) ∉ C →
      sS'.sentCipher = sS.sentCipher ∧ sF'.ot.senderMsgs = sF.ot.senderMsgs)
    (h1eq : (1 : Fin 2) ∉ C →
      sS'.recvCipher = sS.recvCipher ∧ sS'.outerAborted = sS.outerAborted ∧
        sF'.ot.receiverChoice = sF.ot.receiverChoice)
    (hbq : fotBoolBackdoor bq ((coupledRealState C sS sF om).2 sid) =
      (.ack, (coupledRealState C sS' sF' om).2 sid)) :
    realStep len κ C (.inr (.inr (.sub sid (.inr bq)))) (coupledRealState C sS sF om) =
      PMF.pure (.inr (.inr (.inr .ack)), coupledRealState C sS' sF' om) :=
  realStep_sub_backdoor_of_proj len κ C sid bq
    (by by_cases h0 : (0 : Fin 2) ∉ C <;> by_cases h1 : (1 : Fin 2) ∉ C <;>
          simp [coupledRealState, h0, h1, h0eq, h1eq])
    hbq fun j => by by_cases hj : j = sid <;> by_cases hlt : j < stringOTCount len κ <;>
      by_cases h1 : (1 : Fin 2) ∉ C <;>
      simp [coupledRealState, hj, hlt, hsub', h1, h1eq, Function.update_of_ne]

/-- Shared `KernelStepProp` no-op discharge for sub-session `.deliver` when the session is already
delivered/aborted or out of range `¬ sid < stringOTCount len κ` (with `0 ∉ C ∨ 1 ∉ C`). -/
theorem step_sub_deliver_noop_of_da_or_ge {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (hH : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∉ C)
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    (sid : ℕ) {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hsupp : ∀ t ∈ (kernel (sS, sF)).support, ∃ om, t = coupledRealState C sS sF om)
    (hcond : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true ∨
      (¬ sid < stringOTCount len κ ∧
        ((sS.sub sid).senderMsgs = none ∨ (sS.sub sid).receiverChoice = none)))
    (hP : Post sS sF) :
    KernelStepProp len κ C kernel Post (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  by_cases hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true
  · exact kernelStep_noop (.inr (.inr (.inr .ack)))
      (idealStep_sub_deliver_noop_da len κ C sid sF hda)
      (fun t ht => let ⟨_, hEq⟩ := hsupp t ht
        hEq ▸ realStep_sub_deliver_noop len κ C sid (Or.inl (by simp [hda]))) hP
  · rcases hcond with h | ⟨hge, hnone⟩
    · exact absurd h hda
    · exact kernelStep_noop (.inr (.inr (.inr .ack)))
        (by rcases hH with h | h <;>
            simp [idealStep_inr, stringOTSim, simDeliverSub, hda, hge, h, stringot_simps])
        (fun t ht => let ⟨_, hEq⟩ := hsupp t ht
          hEq ▸ realStep_sub_deliver_noop len κ C sid (Or.inr <| hnone.elim
            (fun h => Or.inl (by simp [coupledRealState, hge, h]))
            (fun h => Or.inr (by simp [coupledRealState, hge, h])))) hP

/-- Honest sender `0` party-input step specialized to `senderMaskKernel C maskLaw`. -/
theorem step_honestSender_party0 (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {maskLaw : OTMessages (List Bool) → StringOTSimState (stringOTCount len κ) →
      PMF (BitString (stringOTCount len κ) × BitString (stringOTCount len κ))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hml : sF.msgLen = len κ)
    (hmaskNone : ∀ msgs, sF.ot.senderMsgs = none →
      maskLaw (fitOTMessages (len κ) msgs) sS =
        (Probability.PMF.uniformOfFintype (BitString (stringOTCount len κ))).bind fun r0 =>
          (Probability.PMF.uniformOfFintype (BitString (stringOTCount len κ))).map
            fun r1 => (r0, r1))
    (hP0 : Post sS sF)
    (hP1 : ∀ msgs, sF.ot.senderMsgs = none →
      Post sS { sF with ot := { sF.ot with senderMsgs := some (fitOTMessages (len κ) msgs) } }) :
    KernelStepProp len κ C (senderMaskKernel C maskLaw) Post (.inl (0, x)) sS sF :=
  step_party0_of_kernel len κ h0 x hml (coupledRealState C) maskLaw (senderMaskKernel C maskLaw)
    Post (fun _ => rfl) (fun _ => by simp [coupledRealState, h0]) hmaskNone
    (fun msgs r0 r1 _ => coupledRealState_sendSubState h0 sS sF msgs r0 r1) hP0 hP1

/-- Hoist fresh `(seed0, seed1)` sampling in front of an arbitrary mask distribution `μ` during an
active honest-sender `readCipher` step on `coupledRealState C`. -/
theorem bind_realStep_outer_readCipher_active (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    {msgs : OTMessages (List Bool)}
    (hsc : sS.sentCipher = none) (hsm : sF.ot.senderMsgs = some msgs)
    (μ : PMF (BitString (stringOTCount len κ) × BitString (stringOTCount len κ))) :
    (μ.map fun p => coupledRealState C sS sF (some p)).bind
        (realStep len κ C (.inr (.inr (.outer .readCipher)))) =
      (uniformList (len κ * stringOTHashInput len κ)).bind fun seed0 =>
      (uniformList (len κ * stringOTHashInput len κ)).bind fun seed1 =>
      μ.map fun p =>
        let c : StringOTCipher :=
          { seed0, seed1
            ct0 := maskMsg false (len κ) (stringOTHashInput len κ) msgs.m₀ seed0 (List.ofFn p.1)
            ct1 := maskMsg true (len κ) (stringOTHashInput len κ) msgs.m₁ seed1 (List.ofFn p.2) }
        (.inr (.inl (.cipher (some c))),
          coupledRealState C { sS with sentCipher := some c } sF (some p)) := by
  rw [PMF.bind_map]
  simp only [PMF.map, Function.comp_def]
  rw [← Probability.PMF.bind_congr_on_support _ _ _ (fun _ _ => _root_.PMF.bind_comm μ _ _),
    ← _root_.PMF.bind_comm μ]
  refine Probability.PMF.bind_congr_on_support μ _ _ fun p _ => ?_
  rw [realStep_outer_readCipher_active len κ h0 (msgs := msgs) (r0 := List.ofFn p.1)
    (r1 := List.ofFn p.2) (by simp [coupledRealState, h0, hsc])
    (by simp [coupledRealState, h0, hsm]) (by simp [coupledRealState, h0])]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
  rw [PMF.map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => congrArg PMF.pure <| by
    simp [coupledRealState, h0, hsm]

/-- Real-world `corruptCipher` step on any eager state: sets `receiver.recvCipher := some c` iff
the guard `(0 ∈ C && 1 ∉ C && !aborted && recvCipher.isNone)` holds. -/
theorem realStep_outer_corruptCipher_eq (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (c : StringOTCipher) (s : StringOTState × (ℕ → OTState Bool)) :
    realStep len κ C (.inr (.inr (.outer (.corruptCipher c)))) s =
      PMF.pure (.inr (.inl .ack),
        if (0 : Fin 2) ∈ C && (1 : Fin 2) ∉ C && !s.1.receiver.aborted &&
            s.1.receiver.recvCipher.isNone then
          ({ s.1 with receiver := { s.1.receiver with recvCipher := some c } }, s.2)
        else s) := by
  rw [realStep_outer]
  simp only [stringOTHybrid, StateT.run]
  split_ifs <;> uc_norm [stringot_simps]

/-- Shared invariant core for honest-receiver (`1 ∉ C`) simulations (`BothHonest` and
`CorruptSender`). -/
structure HonestRecvInv (l M : ℕ)
    (sS : StringOTSimState (2 * l + M)) (sF : FixedLenOTState) : Prop where
  /-- `fotFixedLen` records target message width `l`. -/
  msgLen_eq : sF.msgLen = l
  /-- Ideal `delivered` flag matches `sS.idealDelivered`. -/
  idealDel_eq : sF.ot.delivered = sS.idealDelivered
  /-- Ideal `aborted` flag matches `sS.idealAborted`. -/
  idealAb_eq : sF.ot.aborted = sS.idealAborted
  /-- Ideal delivery and abort never hold simultaneously. -/
  not_both : ¬ (sS.idealDelivered = true ∧ sS.idealAborted = true)
  /-- No active sub-OT session is simultaneously delivered and aborted. -/
  sub_not_both : ∀ i : Fin (2 * l + M),
    ¬ ((sS.sub i.val).delivered = true ∧ (sS.sub i.val).aborted = true)
  /-- Any delivered active sub-OT session implies receiver `1` has submitted its choice bit. -/
  sub_del_rc : ∀ i : Fin (2 * l + M), (sS.sub i.val).delivered = true →
    sF.ot.receiverChoice.isSome = true
  /-- Ideal abort holds iff either the outer channel or some active sub-OT session aborted. -/
  ab_iff : sS.idealAborted = true ↔
    sS.outerAborted = true ∨ ∃ i : Fin (2 * l + M), (sS.sub i.val).aborted = true
  /-- Ideal delivery holds iff not outer-aborted, all active sub-OTs delivered, and cipher arrived.
  -/
  del_iff : sS.idealDelivered = true ↔
    sS.outerAborted = false ∧ sS.allDelivered = true ∧ sS.recvCipher.isSome = true

/-- Initial states `({}, { msgLen := l })` satisfy `HonestRecvInv` when `0 < 2 * l + M`. -/
theorem HonestRecvInv.init {l M : ℕ} (hpos : 0 < 2 * l + M) :
    HonestRecvInv l M ({} : StringOTSimState (2 * l + M)) { msgLen := l } :=
  ⟨rfl, rfl, rfl, by simp, fun _ => by simp, fun _ h => by simp at h, by simp,
    iff_of_false (by simp) fun ⟨_, h, _⟩ => by
      simpa using (allDelivered_eq_true_iff ({} : StringOTSimState (2 * l + M))).mp h ⟨0, hpos⟩⟩

/-- If any active sub-OT session `sid < 2 * l + M` is undelivered, `sS.idealDelivered = false`. -/
theorem HonestRecvInv.idealDelivered_false_of_sub_not_delivered {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    (hI : HonestRecvInv l M sS sF) {sid : ℕ} (hlt : sid < 2 * l + M)
    (hnd : (sS.sub sid).delivered = false) : sS.idealDelivered = false :=
  Bool.eq_false_iff.mpr fun hd =>
    absurd ((allDelivered_eq_true_iff sS).mp (hI.del_iff.mp hd).2.1 ⟨sid, hlt⟩) (by simp [hnd])

/-- Update preservation for `HonestRecvInv` under a single sub-session write `Function.update`. -/
theorem HonestRecvInv.sub_update {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF sF' : FixedLenOTState}
    (hI : HonestRecvInv l M sS sF) (sid : ℕ) (v : OTState Bool)
    (idDel idAb : Bool)
    (hml : sF'.msgLen = l) (hdelF : sF'.ot.delivered = idDel) (habF : sF'.ot.aborted = idAb)
    (hnb : ¬ (idDel = true ∧ idAb = true))
    (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice)
    (hsubNb : sid < 2 * l + M → ¬ (v.delivered = true ∧ v.aborted = true))
    (hsubDel : sid < 2 * l + M → v.delivered = true → sF.ot.receiverChoice.isSome = true)
    (habIff : idAb = true ↔ sS.outerAborted = true ∨
      ∃ i : Fin (2 * l + M), (Function.update sS.sub sid v i.val).aborted = true)
    (hdelIff : idDel = true ↔ sS.outerAborted = false ∧
      ({ sS with sub := Function.update sS.sub sid v } :
        StringOTSimState (2 * l + M)).allDelivered = true ∧ sS.recvCipher.isSome = true) :
    HonestRecvInv l M
      { sS with sub := Function.update sS.sub sid v, idealDelivered := idDel, idealAborted := idAb }
      sF' :=
  ⟨hml, hdelF, habF, hnb,
    fun i => by
      by_cases hi : i.val = sid
      · update_simp using hsubNb (hi ▸ i.isLt)
      · update_simp using hI.sub_not_both i,
    fun i hi => hrc'.symm ▸ if heq : i.val = sid then
        hsubDel (heq ▸ i.isLt) (by update_simp at hi; exact hi)
      else hI.sub_del_rc i (by update_simp at hi; exact hi),
    habIff, hdelIff⟩

/-- `HonestRecvInv` preservation when active sub-session `sid` is delivered and triggers ideal
delivery (`idealDelivered := true`). -/
private theorem HonestRecvInv.sub_deliver_trig {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF sF' : FixedLenOTState}
    (hI : HonestRecvInv l M sS sF) {sid : ℕ} (hna : (sS.sub sid).aborted = false)
    (hrcT : sF.ot.receiverChoice.isSome = true) (hnoOut : sS.outerAborted = false)
    (hnoAb : sS.idealAborted = false) (hrcS : sS.recvCipher.isSome = true)
    (hall1 : ({ sS with
      sub := Function.update sS.sub sid { sS.sub sid with delivered := true } }).allDelivered =
      true)
    (hml : sF'.msgLen = l) (hdelF : sF'.ot.delivered = true)
    (habF : sF'.ot.aborted = sS.idealAborted)
    (hrc' : sF'.ot.receiverChoice = sF.ot.receiverChoice) :
    HonestRecvInv l M
      { sS with
        sub := Function.update sS.sub sid { sS.sub sid with delivered := true }
        idealDelivered := true } sF' :=
  hI.sub_update sid { sS.sub sid with delivered := true } true sS.idealAborted hml hdelF habF
    (by simp [hnoAb]) hrc' (fun _ => by simp [hna]) (fun _ _ => hrcT)
    (by simpa only [update_sub_field_eq OTState.aborted sS.sub sid
          { sS.sub sid with delivered := true } rfl] using hI.ab_iff)
    (iff_of_true rfl ⟨hnoOut, hall1, hrcS⟩)

/-- `HonestRecvInv` preservation when active sub-session `sid` is delivered without triggering ideal
delivery. -/
private theorem HonestRecvInv.sub_deliver_not_trig {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    (hI : HonestRecvInv l M sS sF) {sid : ℕ} (hlt : sid < 2 * l + M)
    (hnd : (sS.sub sid).delivered = false) (hna : (sS.sub sid).aborted = false)
    (hrcT : sF.ot.receiverChoice.isSome = true)
    (hnotReady : ¬ (sS.outerAborted = false ∧
      ({ sS with
        sub := Function.update sS.sub sid { sS.sub sid with delivered := true } }).allDelivered =
        true ∧ sS.recvCipher.isSome = true)) :
    HonestRecvInv l M
      { sS with sub := Function.update sS.sub sid { sS.sub sid with delivered := true } } sF :=
  hI.sub_update sid { sS.sub sid with delivered := true } sS.idealDelivered sS.idealAborted
    hI.msgLen_eq hI.idealDel_eq hI.idealAb_eq hI.not_both rfl (fun _ => by simp [hna])
    (fun _ _ => hrcT)
    (by simpa only [update_sub_field_eq OTState.aborted sS.sub sid
          { sS.sub sid with delivered := true } rfl] using hI.ab_iff)
    (by simpa [hI.idealDelivered_false_of_sub_not_delivered hlt hnd] using hnotReady)

/-- `HonestRecvInv` preservation when an outer abort marks `outerAborted` and `idealAborted`. -/
theorem HonestRecvInv.outer_abort {l M : ℕ}
    {sS : StringOTSimState (2 * l + M)} {sF : FixedLenOTState}
    (hI : HonestRecvInv l M sS sF) (hnd : sS.idealDelivered = false) :
    HonestRecvInv l M { sS with outerAborted := true, idealAborted := true }
      { sF with ot := { sF.ot with aborted := true } } :=
  { hI with
    idealDel_eq := hI.idealDel_eq, idealAb_eq := rfl, not_both := by simp [hnd]
    ab_iff := by simp, del_iff := by simp [hnd] }

/-- Shared honest-receiver (`1 ∉ C`) party-`1` step (`send`, `choose`, `query`) across
`BothHonest` and `CorruptSender`. -/
theorem step_honestRecv_party1 (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (x : OTInput (List Bool))
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : HonestRecvInv (len κ) (stringOTHashInput len κ) sS sF)
    (hsupp : ∀ t ∈ (kernel (sS, sF)).support, ∃ om, t = coupledRealState C sS sF om)
    (hchooseKer : ∀ b, sF.ot.receiverChoice.isNone = true →
      kernel (sS, { sF with ot := { sF.ot with receiverChoice := some b } }) =
        (kernel (sS, sF)).map fun t =>
          ({ t.1 with receiver := { t.1.receiver with choice := some b } },
            chooseSubState b (stringOTCount len κ) t.2))
    (hdec : ∀ t ∈ (kernel (sS, sF)).support,
      sS.idealAborted = false → sS.outerAborted = false → sS.allDelivered = true →
      (∀ i : Fin (stringOTCount len κ), (sS.sub i.val).aborted = false) →
      ∃ bits : ℕ → Bool,
        (∀ i < stringOTCount len κ, (t.2 i).receiverOutput = some (.delivered (bits i))) ∧
        ∀ c b, sS.recvCipher = some c → sF.ot.receiverChoice = some b →
          ∃ msgs, sF.ot.senderMsgs = some msgs ∧
            maskMsg b (len κ) (stringOTHashInput len κ) (c.ct b) (c.seed b)
              (List.ofFn fun i : Fin (stringOTCount len κ) => bits i.val) = msgs.select b)
    (hP0 : Post sS sF)
    (hPchoose : ∀ b, sF.ot.receiverChoice.isNone = true →
      Post sS { sF with ot := { sF.ot with receiverChoice := some b } }) :
    KernelStepProp len κ C kernel Post (.inl (1, x)) sS sF := by
  cases x with
  | send msgs =>
    exact kernelStep_noop none (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput])
      (fun t _ => realStep_party1_send len κ h1 msgs t) hP0
  | choose b =>
    by_cases hrc : sF.ot.receiverChoice.isNone = true
    · exact kernelStep_of_pure none _
        (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput, hrc])
        (fun t ht => let ⟨_, hEq⟩ := hsupp t ht
          hEq ▸ realStep_party1_choose_of_none len κ h1 b (by simp [coupledRealState, h1, hrc]))
        (hchooseKer b hrc) (hPchoose b hrc)
    · exact kernelStep_noop none (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput, hrc])
        (fun t ht => let ⟨_, hEq⟩ := hsupp t ht
          hEq ▸ realStep_party1_choose_of_some len κ h1 b
            (by simp [coupledRealState, h1, Bool.eq_false_iff.mpr hrc])) hP0
  | query =>
    refine kernelStep_noop sF.ot.receiverOutput
      (by simp [idealStep_inl_of_notMem len κ h1, fotFixedLenInput]) (fun t ht => ?_) hP0
    obtain ⟨om, rfl⟩ := hsupp t ht
    rw [realStep_party1_query len κ h1, show (coupledRealState C sS sF om).1.receiver =
      { choice := sF.ot.receiverChoice, recvCipher := sS.recvCipher, aborted := sS.outerAborted }
      by simp [coupledRealState, h1]]
    refine congrArg (fun r => PMF.pure (r, _)) <| receiver_query_of_sub_eq
      (fun i => coupledRealState_sub_delivered C sS sF om i.val)
      (fun i => coupledRealState_sub_aborted C sS sF om i.val)
      hI.idealDel_eq hI.idealAb_eq hI.ab_iff (fun h => (hI.del_iff.mp h).2.1)
      fun hab hnoOut hdel hnoSub => ?_
    obtain ⟨bits, hsubOut, hmask⟩ := hdec _ ht hab hnoOut hdel hnoSub
    rw [pollSubState_eq_ready hsubOut]
    rcases hch : sF.ot.receiverChoice with _ | b
    · simp [OTState.receiverOutput, hI.idealAb_eq, hab, hI.idealDel_eq, hch]
    · rcases hrc : sS.recvCipher with _ | c
      · simp [OTState.receiverOutput, hI.idealAb_eq, hab, hI.idealDel_eq,
          show sS.idealDelivered = false by grind [hI.del_iff]]
      · obtain ⟨_, hsm, hEq⟩ := hmask c b hrc hch
        simp [OTState.receiverOutput, hI.idealAb_eq, hab, hI.idealDel_eq,
          hI.del_iff.mpr ⟨hnoOut, hdel, by simp [hrc]⟩, hsm, hch, hEq]

/-- Shared honest-receiver (`1 ∉ C`) outer `abort` step specialized to `coupledRealState C` and
`HonestRecvInv`. -/
theorem step_coupled_honestRecv_outer_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C)
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : HonestRecvInv (len κ) (stringOTHashInput len κ) sS sF)
    (hsupp : ∀ t ∈ (kernel (sS, sF)).support, ∃ om, t = coupledRealState C sS sF om)
    (hreadySm : ∀ t ∈ (kernel (sS, sF)).support, sS.allDelivered = true →
      ∀ i < stringOTCount len κ, (t.2 i).senderMsgs.isSome = true)
    (hkerAb : kernel ({ sS with outerAborted := true, idealAborted := true },
        { sF with ot := { sF.ot with aborted := true } }) =
      (kernel (sS, sF)).map fun t =>
        ({ t.1 with receiver := { t.1.receiver with aborted := true } }, t.2))
    (hP0 : Post sS sF)
    (hP1 : sS.idealDelivered = false →
      Post { sS with outerAborted := true, idealAborted := true }
        { sF with ot := { sF.ot with aborted := true } }) :
    KernelStepProp len κ C kernel Post (.inr (.inr (.outer .abort))) sS sF :=
  step_honestRecv_outer_abort len κ h1 kernel Post hI.idealDel_eq hI.idealAb_eq
    (fun h => ⟨(hI.del_iff.mp h).2.1, (hI.del_iff.mp h).2.2⟩)
    (fun t ht => let ⟨_, hEq⟩ := hsupp t ht
      by simp [hEq, coupledRealState, h1])
    (fun t ht => by
      obtain ⟨om, rfl⟩ := hsupp t ht
      simpa [coupledRealState, h1] using honestRecv_abort_ready_iff (sF := sF)
        (fun i => coupledRealState_sub_delivered C sS sF om i.val)
        (fun i => coupledRealState_sub_aborted C sS sF om i.val) fun hdel => by
          have hall := (allDelivered_eq_true_iff sS).mp hdel
          have hrcF := hI.sub_del_rc ⟨0, stringOTCount_pos len κ⟩
            (hall ⟨0, stringOTCount_pos len κ⟩)
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrcF
          refine ⟨hrcF, fun i => (((coupledRealState C sS sF om).2 i).senderMsgs.map
            (·.select b)).getD false, fun i hi => ?_⟩
          obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp (hreadySm _ ht hdel i hi)
          simp [OTState.receiverOutput, Bool.eq_false_iff.mpr fun ha =>
              hI.sub_not_both ⟨i, hi⟩ ⟨hall ⟨i, hi⟩, ha⟩, hall ⟨i, hi⟩, hm,
            show ((coupledRealState C sS sF om).2 i).receiverChoice = some b by
              simp [coupledRealState, hi, h1, hb]])
    hkerAb hP0 hP1

/-- Shared honest-receiver (`1 ∉ C`) sub-session `.abort` step handling all 4 cases (`delivered`,
triggered ideal abort, already-aborted in-range, and out-of-range). -/
theorem step_honestRecv_sub_abort (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : HonestRecvInv (len κ) (stringOTHashInput len κ) sS sF)
    (hsupp : ∀ t ∈ (kernel (sS, sF)).support, ∃ om, t = coupledRealState C sS sF om)
    (hkerUpd : ∀ (idAb : Bool) (sF' : FixedLenOTState),
      sF'.ot.senderMsgs = sF.ot.senderMsgs → sF'.ot.receiverChoice = sF.ot.receiverChoice →
      kernel ({ sS with
          sub := Function.update sS.sub sid { sS.sub sid with aborted := true }
          idealAborted := idAb }, sF') =
        (kernel (sS, sF)).map fun t =>
          (t.1, Function.update t.2 sid { t.2 sid with aborted := true }))
    (hP0 : Post sS sF)
    (hPtrig : (sS.sub sid).delivered = false → sid < stringOTCount len κ →
      sS.idealDelivered = false →
      HonestRecvInv (len κ) (stringOTHashInput len κ)
        { sS with
          sub := Function.update sS.sub sid { sS.sub sid with aborted := true }
          idealAborted := true }
        { sF with ot := { sF.ot with aborted := true } } →
      Post { sS with
          sub := Function.update sS.sub sid { sS.sub sid with aborted := true }
          idealAborted := true }
        { sF with ot := { sF.ot with aborted := true } })
    (hPge : (sS.sub sid).delivered = false → ¬ sid < stringOTCount len κ →
      HonestRecvInv (len κ) (stringOTHashInput len κ)
        { sS with sub := Function.update sS.sub sid { sS.sub sid with aborted := true } } sF →
      Post { sS with sub := Function.update sS.sub sid { sS.sub sid with aborted := true } } sF) :
    KernelStepProp len κ C kernel Post (.inr (.inr (.sub sid (.inr .abort)))) sS sF := by
  cases hdel : (sS.sub sid).delivered with
  | true =>
    exact kernelStep_noop (.inr (.inr (.inr .ack))) (idealStep_sub_abort_noop len κ C sid sF hdel)
      (fun t ht => let ⟨_, hEq⟩ := hsupp t ht
        hEq ▸ realStep_sub_abort_noop len κ C sid (by simp [hdel])) hP0
  | false =>
    let v : OTState Bool := { sS.sub sid with aborted := true }
    have hreal (t) (ht : t ∈ (kernel (sS, sF)).support) :
        realStep len κ C (.inr (.inr (.sub sid (.inr .abort)))) t =
          PMF.pure (.inr (.inr (.inr .ack)),
            (t.1, Function.update t.2 sid { t.2 sid with aborted := true })) := by
      obtain ⟨_, rfl⟩ := hsupp t ht
      exact realStep_sub_backdoor_of_proj len κ C sid .abort rfl
        (by simp [fotBoolBackdoor, hdel]) fun _ => rfl
    by_cases hlt : sid < stringOTCount len κ
    · have hnotDel := hI.idealDelivered_false_of_sub_not_delivered hlt hdel
      have hIab := hI.sub_update (sF' := { sF with ot := { sF.ot with aborted := true } })
        sid v sS.idealDelivered true hI.msgLen_eq hI.idealDel_eq rfl (by simp [hnotDel]) rfl
        (fun _ => by simp [v, hdel]) (fun _ h => by simp [v, hdel] at h)
        (iff_of_true rfl (Or.inr ⟨⟨sid, hlt⟩, by simp [v]⟩))
        (by simpa only [allDelivered_update_of_delivered_eq sS sid v rfl] using hI.del_iff)
      refine kernelStep_of_pure (.inr (.inr (.inr .ack))) _ ?_ hreal
        (hkerUpd true { sF with ot := { sF.ot with aborted := true } } rfl rfl)
        (hPtrig hdel hlt hnotDel hIab)
      by_cases hab : sS.idealAborted = true
      · have hsF : { sF with ot := { sF.ot with aborted := true } } = sF := by
          rcases sF with ⟨_, ⟨_, _, _, _⟩⟩
          grind [hI.idealAb_eq]
        simp [idealStep_inr, stringOTSim, hdel, hlt, h1, hnotDel, hab, stringot_simps, hsF]
      · exact idealStep_sub_abort_trig len κ h1 sid hlt hdel hI.idealDel_eq hnotDel (by grind)
    · have hne (j : Fin (stringOTCount len κ)) : j.val ≠ sid := fun h => hlt (h ▸ j.isLt)
      exact kernelStep_of_pure (.inr (.inr (.inr .ack))) _
        (by simp [idealStep_inr, stringOTSim, hdel, hlt, stringot_simps]) hreal
        (hkerUpd sS.idealAborted sF rfl rfl)
        (hPge hdel hlt <| hI.sub_update (sF' := sF) sid v sS.idealDelivered sS.idealAborted
          hI.msgLen_eq hI.idealDel_eq hI.idealAb_eq hI.not_both rfl (fun _ => by simp [v, hdel])
          (fun h => absurd h hlt) (by simpa only [Function.update_of_ne (hne _)] using hI.ab_iff)
          (by simpa only [allDelivered_update_of_delivered_eq sS sid v rfl] using hI.del_iff))

/-- Ideal-world sub-session `.deliver` step for an honest receiver (`1 ∉ C`) when the sub-session
is active (`sid < N`, not delivered/aborted) and not yet ready (`¬ (senderReady ∧ receiverReady)`).
-/
private theorem idealStep_sub_deliver_honestRecv_noop (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sid : ℕ) {sS : StringOTSimState (stringOTCount len κ)}
    {sF : FixedLenOTState} (hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = false)
    (hlt : sid < stringOTCount len κ)
    (hnotReady : ((if (0 : Fin 2) ∈ C then (sS.sub sid).senderMsgs.isSome
      else sF.ot.senderMsgs.isSome) && sF.ot.receiverChoice.isSome) = false) :
    idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      PMF.pure (.inr (.inr (.inr .ack)), (sS, sF)) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · cases hsm : (sS.sub sid).senderMsgs
    · simp [idealStep_inr, stringOTSim, simDeliverSub, hda, hlt, h0, h1, hsm, stringot_simps]
    · simp [idealStep_inr, stringOTSim, simDeliverSub, hda, hlt, h0, h1, hsm, stringot_simps,
        OTState.status, show sF.ot.receiverChoice.isSome = false by grind]
  · simp [idealStep_inr, stringOTSim, simDeliverSub, hda, hlt, h0, h1, stringot_simps,
      OTState.status, show ¬ (sF.ot.senderMsgs.isSome = true ∧
        sF.ot.receiverChoice.isSome = true) by grind]

/-- Ideal-world sub-session `.deliver` step for an honest receiver (`1 ∉ C`) when the active
sub-session is ready (`senderReady ∧ receiverReady`) and triggers ideal delivery. -/
private theorem idealStep_sub_deliver_honestRecv_trig (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sid : ℕ) {sS : StringOTSimState (stringOTCount len κ)}
    {sF : FixedLenOTState} {c : StringOTCipher}
    (hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = false)
    (hlt : sid < stringOTCount len κ) (hrcT : sF.ot.receiverChoice.isSome = true)
    (hsm0 : (0 : Fin 2) ∉ C → sF.ot.senderMsgs.isSome = true)
    (hsm1 : (0 : Fin 2) ∈ C → (sS.sub sid).senderMsgs.isSome = true)
    (hml : sF.msgLen = len κ) (habEq : sF.ot.aborted = sS.idealAborted)
    (hnoOut : sS.outerAborted = false) (hnotDel : sS.idealDelivered = false)
    (hnoAb : sS.idealAborted = false) (hrcC : sS.recvCipher = some c)
    (hcorruptNotDel : (0 : Fin 2) ∈ C → sF.ot.senderMsgs = none)
    (hall1 : ({ sS with
      sub := Function.update sS.sub sid { sS.sub sid with delivered := true } }).allDelivered =
      true) :
    let s1 : StringOTSimState (stringOTCount len κ) :=
      { sS with sub := Function.update sS.sub sid { sS.sub sid with delivered := true } }
    let sF' : FixedLenOTState :=
      if (0 : Fin 2) ∈ C then
        { msgLen := len κ
          ot := { senderMsgs := some (s1.extractMsgs (len κ) (stringOTHashInput len κ) c)
                  receiverChoice := sF.ot.receiverChoice, delivered := true, aborted := false } }
      else { sF with ot := { sF.ot with delivered := true } }
    idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      PMF.pure (.inr (.inr (.inr .ack)), ({ s1 with idealDelivered := true }, sF')) := by
  intro s1 sF'
  have hall : (List.finRange (stringOTCount len κ)).all (fun i =>
      (Function.update sS.sub sid { sS.sub sid with delivered := true } i.val).delivered) = true :=
    hall1
  by_cases h0 : (0 : Fin 2) ∈ C
  · have hsn : (sS.sub sid).senderMsgs.isNone = false := by
      cases h : (sS.sub sid).senderMsgs <;> simp_all
    simp [idealStep_inr, stringOTSim, simDeliverSub, hda, hlt, h0, h1, hsn, hcorruptNotDel h0,
      stringot_simps, OTState.status, hrcT, StringOTSimState.allDelivered, hall, hnoOut, hnotDel,
      hnoAb, hrcC, runWith_idealCorruptInput len h0, fotFixedLenInput, hml, fotFixedLenBackdoor,
      habEq, s1, sF']
  · simp [idealStep_inr, stringOTSim, simDeliverSub, hda, hlt, h0, h1, hsm0 h0, stringot_simps,
      OTState.status, hrcT, StringOTSimState.allDelivered, hall, hnoOut, hnotDel, hnoAb, hrcC,
      fotFixedLenBackdoor, habEq, s1, sF']

/-- Ideal-world sub-session `.deliver` step for an honest receiver (`1 ∉ C`) when the active
sub-session is ready (`senderReady ∧ receiverReady`) without triggering ideal delivery. -/
private theorem idealStep_sub_deliver_honestRecv_noTrig (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sid : ℕ) {sS : StringOTSimState (stringOTCount len κ)}
    {sF : FixedLenOTState} (hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = false)
    (hlt : sid < stringOTCount len κ) (hrcT : sF.ot.receiverChoice.isSome = true)
    (hsm0 : (0 : Fin 2) ∉ C → sF.ot.senderMsgs.isSome = true)
    (hsm1 : (0 : Fin 2) ∈ C → (sS.sub sid).senderMsgs.isSome = true)
    (hnoTrig :
      let s1 : StringOTSimState (stringOTCount len κ) :=
        { sS with sub := Function.update sS.sub sid { sS.sub sid with delivered := true } }
      (s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted && !s1.idealDelivered &&
        !s1.idealAborted) = false) :
    idealStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
      PMF.pure (.inr (.inr (.inr .ack)),
        ({ sS with sub := Function.update sS.sub sid { sS.sub sid with delivered := true } },
          sF)) := by
  let s1 : StringOTSimState (stringOTCount len κ) :=
    { sS with sub := Function.update sS.sub sid { sS.sub sid with delivered := true } }
  rw [idealStep_inr]
  by_cases h0 : (0 : Fin 2) ∈ C
  · have hsn : (sS.sub sid).senderMsgs.isNone = false := by
      cases h : (sS.sub sid).senderMsgs <;> simp_all
    simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte,
      h0, h1, hsn, stringot_simps, OTState.status, hrcT, Bool.not_true]
    split_ifs with htr
    · cases h : sS.recvCipher with
      | none => simp [stringot_simps]
      | some _ =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', StringOTSimState.allDelivered] at htr
        exact absurd (by simp [h, htr, StringOTSimState.allDelivered])
          (Bool.eq_false_iff.mp hnoTrig)
    · simp [stringot_simps]
  · simp only [stringOTSim, simDeliverSub, hda, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte,
      h0, h1, hsm0 h0, stringot_simps, OTState.status, hrcT, Bool.and_self]
    split_ifs with htr
    · exact absurd (by simpa [s1] using htr) (Bool.eq_false_iff.mp hnoTrig)
    · simp [stringot_simps]

/-- Shared honest-receiver (`1 ∉ C`) sub-session `.deliver` step unifying `BothHonest` (`0 ∉ C`)
and `CorruptSender` (`0 ∈ C`). -/
theorem step_honestRecv_sub_deliver (len : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (sid : ℕ)
    {kernel : StringOTSimState (stringOTCount len κ) × FixedLenOTState →
      PMF (StringOTState × (ℕ → OTState Bool))}
    {Post : StringOTSimState (stringOTCount len κ) → FixedLenOTState → Prop}
    {sS : StringOTSimState (stringOTCount len κ)} {sF : FixedLenOTState}
    (hI : HonestRecvInv (len κ) (stringOTHashInput len κ) sS sF)
    (hsupp : ∀ t ∈ (kernel (sS, sF)).support, ∃ om, t = coupledRealState C sS sF om ∧
      ((0 : Fin 2) ∉ C → om.isSome = sF.ot.senderMsgs.isSome))
    (hgeNone : ¬ sid < stringOTCount len κ →
      (sS.sub sid).senderMsgs = none ∨ (sS.sub sid).receiverChoice = none)
    (hcorruptNotDel : (0 : Fin 2) ∈ C → sS.idealDelivered = false → sF.ot.senderMsgs = none)
    (hkerUpd : ∀ (idDel : Bool) (sF' : FixedLenOTState),
      ((0 : Fin 2) ∉ C → sF'.ot.senderMsgs = sF.ot.senderMsgs) →
      sF'.ot.receiverChoice = sF.ot.receiverChoice →
      kernel ({ sS with
          sub := Function.update sS.sub sid { sS.sub sid with delivered := true }
          idealDelivered := idDel }, sF') =
        (kernel (sS, sF)).map fun t =>
          (t.1, Function.update t.2 sid { t.2 sid with delivered := true }))
    (hP0 : Post sS sF)
    (hPnoTrig : sid < stringOTCount len κ → (sS.sub sid).delivered = false →
      (sS.sub sid).aborted = false → sF.ot.receiverChoice.isSome = true →
      ((0 : Fin 2) ∉ C → sF.ot.senderMsgs.isSome = true) →
      ((0 : Fin 2) ∈ C → (sS.sub sid).senderMsgs.isSome = true) →
      HonestRecvInv (len κ) (stringOTHashInput len κ)
        { sS with sub := Function.update sS.sub sid { sS.sub sid with delivered := true } } sF →
      Post { sS with sub := Function.update sS.sub sid { sS.sub sid with delivered := true } } sF)
    (hPtrig : ∀ (c : StringOTCipher), sid < stringOTCount len κ →
      (sS.sub sid).delivered = false → (sS.sub sid).aborted = false →
      sF.ot.receiverChoice.isSome = true → sS.recvCipher = some c →
      ((0 : Fin 2) ∉ C → sF.ot.senderMsgs.isSome = true) →
      ((0 : Fin 2) ∈ C → (sS.sub sid).senderMsgs.isSome = true) →
      let s1 : StringOTSimState (stringOTCount len κ) :=
        { sS with sub := Function.update sS.sub sid { sS.sub sid with delivered := true } }
      let sF' : FixedLenOTState :=
        if (0 : Fin 2) ∈ C then
          { msgLen := len κ
            ot := { senderMsgs := some (s1.extractMsgs (len κ) (stringOTHashInput len κ) c)
                    receiverChoice := sF.ot.receiverChoice, delivered := true, aborted := false } }
        else { sF with ot := { sF.ot with delivered := true } }
      HonestRecvInv (len κ) (stringOTHashInput len κ) { s1 with idealDelivered := true } sF' →
      Post { s1 with idealDelivered := true } sF') :
    KernelStepProp len κ C kernel Post (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  by_cases hda : ((sS.sub sid).delivered || (sS.sub sid).aborted) = true
  · exact step_sub_deliver_noop_of_da_or_ge (Or.inr h1) sid
      (fun _ ht => (hsupp _ ht).imp fun _ h => h.1) (Or.inl hda) hP0
  by_cases hlt : sid < stringOTCount len κ
  · have hdaF := Bool.eq_false_iff.mpr hda
    obtain ⟨hnd, hna⟩ := Bool.or_eq_false_iff.mp hdaF
    by_cases hready : ((if (0 : Fin 2) ∈ C then (sS.sub sid).senderMsgs.isSome
        else sF.ot.senderMsgs.isSome) && sF.ot.receiverChoice.isSome) = true
    · have ⟨hrcT, hsm0, hsm1⟩ : sF.ot.receiverChoice.isSome = true ∧
          ((0 : Fin 2) ∉ C → sF.ot.senderMsgs.isSome = true) ∧
          ((0 : Fin 2) ∈ C → (sS.sub sid).senderMsgs.isSome = true) := by grind
      let s1 : StringOTSimState (stringOTCount len κ) :=
        { sS with sub := Function.update sS.sub sid { sS.sub sid with delivered := true } }
      have hreal (t) (ht : t ∈ (kernel (sS, sF)).support) :
          realStep len κ C (.inr (.inr (.sub sid (.inr .deliver)))) t =
            PMF.pure (.inr (.inr (.inr .ack)),
              (t.1, Function.update t.2 sid { t.2 sid with delivered := true })) := by
        obtain ⟨_, rfl, hom⟩ := hsupp t ht
        exact realStep_sub_backdoor_of_proj len κ C sid .deliver rfl (by
          by_cases h0 : (0 : Fin 2) ∈ C <;>
            simp [fotBoolBackdoor, coupledRealState, hlt, h0, h1, hrcT, hna, hsm0, hsm1, hom])
          fun _ => rfl
      have hnotDel := hI.idealDelivered_false_of_sub_not_delivered hlt hnd
      by_cases htrig : (s1.allDelivered && s1.recvCipher.isSome && !s1.outerAborted &&
          !s1.idealDelivered && !s1.idealAborted) = true
      · obtain ⟨c, hrcC⟩ := Option.isSome_iff_exists.mp (show sS.recvCipher.isSome = true by grind)
        have ⟨hnoOut, hnoAb, hall1⟩ :
            sS.outerAborted = false ∧ sS.idealAborted = false ∧ s1.allDelivered = true := by grind
        let sF' : FixedLenOTState :=
          if (0 : Fin 2) ∈ C then
            { msgLen := len κ
              ot := { senderMsgs := some (s1.extractMsgs (len κ) (stringOTHashInput len κ) c)
                      receiverChoice := sF.ot.receiverChoice, delivered := true } }
          else { sF with ot := { sF.ot with delivered := true } }
        have hsF' : sF'.msgLen = len κ ∧ sF'.ot.delivered = true ∧
            sF'.ot.aborted = sS.idealAborted ∧ sF'.ot.receiverChoice = sF.ot.receiverChoice ∧
            ((0 : Fin 2) ∉ C → sF'.ot.senderMsgs = sF.ot.senderMsgs) := by
          by_cases h0 : (0 : Fin 2) ∈ C <;> simp [sF', h0, hI.msgLen_eq, hnoAb, hI.idealAb_eq]
        exact kernelStep_of_pure (.inr (.inr (.inr .ack))) _
          (idealStep_sub_deliver_honestRecv_trig len κ h1 sid hdaF hlt hrcT hsm0 hsm1 hI.msgLen_eq
            hI.idealAb_eq hnoOut hnotDel hnoAb hrcC (fun h0 => hcorruptNotDel h0 hnotDel) hall1)
          hreal (hkerUpd true sF' hsF'.2.2.2.2 hsF'.2.2.2.1)
          (hPtrig c hlt hnd hna hrcT hrcC hsm0 hsm1 <| hI.sub_deliver_trig (sF' := sF') hna hrcT
            hnoOut hnoAb (by simp [hrcC]) hall1 hsF'.1 hsF'.2.1 hsF'.2.2.1 hsF'.2.2.2.1)
      · exact kernelStep_of_pure (.inr (.inr (.inr .ack))) _
          (idealStep_sub_deliver_honestRecv_noTrig len κ h1 sid hdaF hlt hrcT hsm0 hsm1
            (Bool.eq_false_iff.mpr htrig))
          hreal (hkerUpd sS.idealDelivered sF (fun _ => rfl) rfl)
          (hPnoTrig hlt hnd hna hrcT hsm0 hsm1 <| hI.sub_deliver_not_trig hlt hnd hna hrcT
            fun ⟨ho, hall1, _⟩ => absurd (by
              have := idealAborted_false_of_allDelivered_update sid ho hna hI.ab_iff
                hI.sub_not_both hall1
              grind) htrig)
    · exact kernelStep_noop (.inr (.inr (.inr .ack)))
        (idealStep_sub_deliver_honestRecv_noop len κ h1 sid hdaF hlt (Bool.eq_false_iff.mpr hready))
        (fun t ht => let ⟨om, hEq, hom⟩ := hsupp t ht
          hEq ▸ realStep_sub_deliver_noop len κ C sid (Or.inr <| by
            by_cases hrc : sF.ot.receiverChoice.isSome = true
            · refine Or.inl ?_
              by_cases h0 : (0 : Fin 2) ∈ C
              · have hs0 : (sS.sub sid).senderMsgs.isSome = false := by grind
                simp only [coupledRealState, h0, hlt, ↓reduceDIte, not_true_eq_false, ↓reduceIte,
                  hs0]
              · have hs0 : om.isSome = false := (hom h0).trans (by grind)
                simp only [coupledRealState, h0, hlt, ↓reduceDIte, not_false_eq_true, ↓reduceIte,
                  Option.isSome_map, hs0]
            · exact Or.inr (by simp [coupledRealState, h1, hlt, Bool.eq_false_iff.mpr hrc])))
        hP0
  · exact step_sub_deliver_noop_of_da_or_ge (Or.inr h1) sid
      (fun _ ht => (hsupp _ ht).imp fun _ h => h.1) (Or.inr ⟨hlt, hgeNone hlt⟩) hP0

end StringOT

end Cslib.Crypto.Protocols.UC
