/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Ring.BooleanRing

/-!
# Ideal UC Two-Party Coin-Tossing Functionality

Single-bit ideal two-party coin tossing with selective delivery and explicit abort (`fcoin`),
designed as the ideal target for a single-bit commitment-hybrid adaptation of Blum's commit,
guess, and optional reveal sequence ([Blum1983]) in this library's call-bounded,
static-corruption, single-session, pull-based port model (#6043). Budgets count oracle calls and
private coin draws only; local computation is unbounded, and no implication to polynomial-time
ITM UC ([Canetti2020]) is claimed. On the backdoor, a corrupted committer `0` learns the sampled
coin before deciding whether to deliver to receiver `1` or abort, modeling selective delivery in
this protocol (for context on quitting bias when an honest party substitutes a prescribed default
output, see [Cleve1986], §2.2; this file does not prove Cleve's default-output lower bound). See
also [CanettiFischlin2001] and [Goldreich2004].

## Functionality box (textbook style)

```text
+--------------------------------------------------------------------------------+
| Ideal Functionality fcoin                                                      |
| Parties: 0 (committer), 1 (receiver). Static C; captures corrupt0, corrupt1.   |
| State:   corrupt0, corrupt1, started0 := false, started1 := false,             |
|          coin := none, deliv0 := false, deliv1 := false,                       |
|          aborted0 := false, aborted1 := false.                                 |
+--------------------------------------------------------------------------------+
| Party 0 -- CoinTossInput.toss / query  (Party 1 symmetric with *1):            |
|   toss:  if started0, no-op; else if started1 && coin = none, sample           |
|          c <- unifBool and set started0 := true, coin := some c;               |
|          else set started0 := true.  Return none.                              |
|   query: if !started0 -> none; else if aborted0 -> some .abort;                |
|          else if deliv0 -> coin.map .coin; else none.  (Non-consuming poll.)   |
| Backdoor -- CoinTossBackdoor.query / deliver0 / deliver1 / abort0 / abort1:    |
|   query:    return some { started0, started1,                                  |
|             coin := if corrupt0 || deliv0 then coin else none }.               |
|   deliver0: if started0 && started1 && !aborted0, deliv0 := true; ret none.    |
|   deliver1: if !aborted1 && ((corrupt0 && started0) || (!corrupt0 && deliv0)), |
|             set deliv1 := true; return none.                                   |
|   abort0:   if corrupt1 && !deliv0, set aborted0 := true; return none.         |
|   abort1:   if corrupt0 && !deliv1, set aborted1 := true; return none.         |
+--------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

* *Queried backdoor and non-consuming polling.* Both parties submit `CoinTossInput.toss` once and
  poll non-consumingly with `CoinTossInput.query` (returning `none` until `started0` / `started1`
  holds and the output is either delivered or aborted). The adversary pulls status via
  `CoinTossBackdoor.query`.
* *Asymmetric leakage and delivery order.* Captured at `init` (`corrupt0 := decide (0 ∈ C)`,
  `corrupt1 := decide (1 ∈ C)`). `CoinTossBackdoor.query` returns `coin` iff `corrupt0 || deliv0`:
  when `0` is honest, the coin stays hidden until `deliver0` and `deliver1` requires `deliv0`; when
  `0` is corrupted, `0` learns the sampled bit early and `deliver1` requires only `corrupt0 &&
  started0` (mirroring Blum's commit-and-reveal protocol, though party `1` still sees `none` on
  `query` until `started1 = true`, at which point `coin` has been sampled).
* *Counterparty-gated backdoor abort.* Aborts are issued only on the backdoor by the adversary:
  `abort0` succeeds only if `corrupt1 && !deliv0`, and `abort1` succeeds only if
  `corrupt0 && !deliv1` (so with `C = ∅` no abort is possible, and already-delivered parties cannot
  be aborted). In `query`, `aborted*` is checked before `deliv*`, though from the initial state
  `deliv*` and `aborted*` are mutually exclusive.
* *Single private coin draw & no built-in liveness.* The second party's first `toss` calls
  `unifBool` (`ProbComp.unifFin 1`), giving `fcoin_polyBounded : fcoin.toProtocol.PolyBounded 1`
  (counting oracle/coin draws only, not PPT ITM runtime). Delivery is adversary-scheduled.

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. The security meaning of any
theorem mentioning `fcoin` depends on `unifBool`, `CoinTossInput`, `CoinTossOutput`,
`CoinTossBackdoor`, `CoinTossStatus`, `CoinTossState`, and `fcoin` below, together with any
realizing theorem's `Profile` and companion completeness guarantee.

## Main definitions

* `Cslib.Crypto.Protocols.UC.unifBool`: uniform fair Boolean sampler via `ProbComp.unifFin 1`.
* `Cslib.Crypto.Protocols.UC.CoinTossInput`, `Cslib.Crypto.Protocols.UC.CoinTossOutput`,
  `Cslib.Crypto.Protocols.UC.CoinTossBackdoor`, `Cslib.Crypto.Protocols.UC.CoinTossStatus`,
  `Cslib.Crypto.Protocols.UC.CoinTossState`: party and backdoor ports and state for `fcoin`.
* `Cslib.Crypto.Protocols.UC.fcoin`, `Cslib.Crypto.Protocols.UC.FcoinAdversary`: two-party ideal
  coin-tossing functionality and adversary type abbreviation.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_unifBool`, `Cslib.Crypto.Protocols.UC.eval_unifBool_apply`,
  `Cslib.Crypto.Protocols.UC.eval_unifBool_bind_xor`: uniformity and XOR invariance of `unifBool`.
* `Cslib.Crypto.Protocols.UC.fcoin_isBounded`, `Cslib.Crypto.Protocols.UC.fcoin_polyBounded`,
  `Cslib.Crypto.Protocols.UC.corruptRouter_fcoin_isBounded`: call budget `1` per activation.

## References

* [M. Blum, *Coin Flipping by Telephone*][Blum1983]: commit, guess, and optional reveal protocol.
* [R. Cleve, *Limits on the Security of Coin Flips When Half the Processors Are Faulty*][Cleve1986],
  §2.2: quitting bias in two-party coin tossing with default output on abort.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001];
  [O. Goldreich, *Foundations of Cryptography*, Vol. 2][Goldreich2004];
  [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Probability
open scoped ENNReal

/-- Computable single-call fair Boolean sampler via `ProbComp.unifFin 1`. -/
def unifBool : ProbComp Bool := do
  let x ← ProbComp.unifFin 1
  return decide (x.val = 1)

/-- `unifBool` makes at most one call. -/
theorem unifBool_isQueryBounded : unifBool.IsQueryBounded 1 :=
  (OracleComp.IsCostBounded.query (1 : ℕ)).bind_pure

/-- `unifBool` evaluates to the uniform distribution on `Bool`. -/
@[simp] theorem eval_unifBool : unifBool.eval = PMF.uniformOfFintype Bool := by
  simp only [unifBool, ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure]
  relabel_uniform finTwoEquiv

/-- Each Boolean outcome has probability `2⁻¹` under `unifBool`. -/
theorem eval_unifBool_apply (b : Bool) : unifBool.eval b = (2 : ℝ≥0∞)⁻¹ := by
  simp only [eval_unifBool, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]

/-- Masking a uniform Boolean draw on the right by `k` preserves the distribution. -/
theorem eval_unifBool_bind_xor (k : Bool) {α : Type} (f : Bool → PMF α) :
    unifBool.eval.bind (fun b => f (b ^^ k)) = unifBool.eval.bind f := by
  rw [eval_unifBool]
  relabel_uniform (· ^^ k)

/-- Masking a uniform Boolean draw on the left by `k` preserves the distribution. -/
theorem eval_unifBool_bind_xor_left (k : Bool) {α : Type} (f : Bool → PMF α) :
    unifBool.eval.bind (fun b => f (k ^^ b)) = unifBool.eval.bind f := by
  simp only [Bool.xor_comm k]
  exact eval_unifBool_bind_xor k f

/-- Party inputs to `fcoin`: `toss` initiates participation and `query` polls for output. -/
inductive CoinTossInput : Type | toss | query deriving DecidableEq, Repr

/-- Party outputs of `fcoin`: the shared coin bit `coin b`, or explicit `abort`. -/
inductive CoinTossOutput : Type | coin (b : Bool) | abort deriving DecidableEq, Repr

/-- Backdoor queries of `fcoin` for simulator-controlled delivery and unfair abort. -/
inductive CoinTossBackdoor : Type | query | deliver0 | deliver1 | abort0 | abort1
  deriving DecidableEq, Repr

/-- Status snapshot returned on `CoinTossBackdoor.query` (`coin` leaks only on `corrupt0` or
`deliv0`). -/
structure CoinTossStatus : Type where
  /-- Whether party `0` has submitted `toss`. -/
  started0 : Bool
  /-- Whether party `1` has submitted `toss`. -/
  started1 : Bool
  /-- Sampled coin bit when visible to the adversary (`corrupt0` or `deliv0`), else `none`. -/
  coin : Option Bool
  deriving DecidableEq, Repr

/-- Internal state of `fcoin`. -/
structure CoinTossState : Type where
  /-- Whether party `0` is statically corrupted (set once at `init`). -/
  corrupt0 : Bool := false
  /-- Whether party `1` is statically corrupted (set once at `init`). -/
  corrupt1 : Bool := false
  /-- Whether party `0` has submitted `toss` (set irreversibly on party `0`'s first `toss`). -/
  started0 : Bool := false
  /-- Whether party `1` has submitted `toss` (set irreversibly on party `1`'s first `toss`). -/
  started1 : Bool := false
  /-- Shared fair coin bit, sampled once when the second party submits `toss`. -/
  coin : Option Bool := none
  /-- Whether output has been released to party `0` (set by `deliver0` when both parties have
  tossed and party `0` is not aborted). -/
  deliv0 : Bool := false
  /-- Whether output has been released to party `1` (set by `deliver1` when party `1` is not
  aborted and either `0` is corrupted and has tossed, or `0` is honest and `deliv0` holds). -/
  deliv1 : Bool := false
  /-- Whether party `0` has been aborted (set by `abort0` only when party `1` is corrupted and
  `deliv0` is still `false`). -/
  aborted0 : Bool := false
  /-- Whether party `1` has been aborted (set by `abort1` only when party `0` is corrupted and
  `deliv1` is still `false`). -/
  aborted1 : Bool := false
  deriving DecidableEq, Repr

/-- Ideal two-party single-bit coin tossing with selective delivery and explicit abort (target for
the commitment-hybrid adaptation of [Blum1983]; compare selective quitting in [Cleve1986], §2.2):
samples a fair bit on the second party's first `toss`, hides `coin` until `deliver0` when `0` is
honest, leaks early when `0` is corrupted (so a corrupted `0` may selectively deliver or abort
depending on the bit), and permits `abort0` (resp. `abort1`) only when `1` (resp. `0`) is
corrupted and target party `0` (resp. `1`) has not yet been delivered. -/
def fcoin : IdealFunctionality 2 CoinTossInput CoinTossOutput
    CoinTossBackdoor (Option CoinTossStatus) where
  State := CoinTossState
  init _ C := pure { corrupt0 := decide ((0 : Fin 2) ∈ C), corrupt1 := decide ((1 : Fin 2) ∈ C) }
  onInput i x s :=
    if i = 0 then match x with
      | .toss =>
        if s.started0 then pure (none, s)
        else if s.started1 && s.coin.isNone then do
          let c ← unifBool; return (none, { s with started0 := true, coin := some c })
        else pure (none, { s with started0 := true })
      | .query => pure (if !s.started0 then none else if s.aborted0 then some .abort
          else if s.deliv0 then s.coin.map .coin else none, s)
    else match x with
      | .toss =>
        if s.started1 then pure (none, s)
        else if s.started0 && s.coin.isNone then do
          let c ← unifBool; return (none, { s with started1 := true, coin := some c })
        else pure (none, { s with started1 := true })
      | .query => pure (if !s.started1 then none else if s.aborted1 then some .abort
          else if s.deliv1 then s.coin.map .coin else none, s)
  onBackdoor q s := match q with
    | .query => pure (some ⟨s.started0, s.started1,
        if s.corrupt0 || s.deliv0 then s.coin else none⟩, s)
    | .deliver0 => pure (none,
        if s.started0 && s.started1 && !s.aborted0 then { s with deliv0 := true } else s)
    | .deliver1 => pure (none,
        if !s.aborted1 && ((s.corrupt0 && s.started0) || (!s.corrupt0 && s.deliv0))
        then { s with deliv1 := true } else s)
    | .abort0 => pure (none, if s.corrupt1 && !s.deliv0 then { s with aborted0 := true } else s)
    | .abort1 => pure (none, if s.corrupt0 && !s.deliv1 then { s with aborted1 := true } else s)

/-- Every activation of `fcoin` makes at most one call (including from unreachable states). -/
theorem fcoin_isBounded (κ : ℕ) (C : Finset (Fin 2)) : (fcoin.toProtocol κ C).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> apply Machine.isQueryBounded_sample
  · change ((fcoin.onInput i x).run s).IsQueryBounded 1
    dsimp only [fcoin, StateT.run]; cases x <;> split_ifs <;>
      first | exact OracleComp.IsCostBounded.pure _ 1
            | exact unifBool_isQueryBounded.bind_pure
  · change ((fcoin.onBackdoor q).run s).IsQueryBounded 1
    cases q <;> exact OracleComp.IsCostBounded.pure _ 1

/-- `fcoin` has polynomial call budget `1`. -/
theorem fcoin_polyBounded : fcoin.toProtocol.PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]; exact fcoin_isBounded κ C

/-- Routing corruptions around `fcoin` preserves the per-activation call budget `1`. -/
theorem corruptRouter_fcoin_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (fcoin.toProtocol κ C)).IsBounded 1 :=
  isBounded_routeCorrupt C (fcoin_isBounded κ C)

/-- Adversaries and simulators facing `fcoin`. -/
abbrev FcoinAdversary (AdvQ AdvR : Type) : Type 1 :=
  ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) AdvQ AdvR

end Cslib.Crypto.Protocols.UC
end
