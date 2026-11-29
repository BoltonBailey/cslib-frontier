/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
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
  ((OracleComp.IsCostBounded.query (1 : ℕ)).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `unifBool` evaluates to the uniform distribution on `Bool`. -/
@[simp] theorem eval_unifBool : unifBool.eval = PMF.uniformOfFintype Bool := by
  have h : unifBool.eval = (PMF.uniformOfFintype (Fin 2)).map finTwoEquiv := by
    simp only [unifBool, ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure]
    change (PMF.uniformOfFintype (Fin 2)).bind (fun x => PMF.pure (decide (x.val = 1))) =
      (PMF.uniformOfFintype (Fin 2)).bind (fun x => PMF.pure (finTwoEquiv x))
    congr 1
  exact h.trans (PMF.uniformOfFintype_map_equiv finTwoEquiv)

/-- Each Boolean outcome has probability `2⁻¹` under `unifBool`. -/
theorem eval_unifBool_apply (b : Bool) : unifBool.eval b = (2 : ℝ≥0∞)⁻¹ := by
  simp only [eval_unifBool, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]

/-- Masking a uniform Boolean draw on the right by `k` preserves the distribution. -/
theorem eval_unifBool_bind_xor (k : Bool) {α : Type} (f : Bool → PMF α) :
    unifBool.eval.bind (fun b => f (b ^^ k)) = unifBool.eval.bind f := by
  simpa only [eval_unifBool, ← Bool.add_eq_xor] using
    Cslib.Probability.PMF.uniformOfFintype_bind_add_right k f

/-- Masking a uniform Boolean draw on the left by `k` preserves the distribution. -/
theorem eval_unifBool_bind_xor_left (k : Bool) {α : Type} (f : Bool → PMF α) :
    unifBool.eval.bind (fun b => f (k ^^ b)) = unifBool.eval.bind f := by
  simpa only [eval_unifBool, ← Bool.add_eq_xor] using
    Cslib.Probability.PMF.uniformOfFintype_bind_add_left k f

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
            | exact (unifBool_isQueryBounded.bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · change ((fcoin.onBackdoor q).run s).IsQueryBounded 1
    cases q <;> exact OracleComp.IsCostBounded.pure _ 1

/-- `fcoin` has polynomial call budget `1`. -/
theorem fcoin_polyBounded : fcoin.toProtocol.PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]; exact fcoin_isBounded κ C

/-- Routing corruptions around `fcoin` preserves the per-activation call budget `1`. -/
theorem corruptRouter_fcoin_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (fcoin.toProtocol κ C)).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q <;> (try by_cases hi : i ∈ C) <;>
    dsimp only [corruptRouter, routeNet] <;> (try simp only [hi, ↓reduceIte]) <;>
    first | exact OracleComp.IsCostBounded.pure _ 1 | exact (fcoin_isBounded κ C).2 _ s
          | (erw [StateT.run_map]; exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
              ((fcoin_isBounded κ C).2 _ s))

/-- Adversaries and simulators facing `fcoin`. -/
abbrev FcoinAdversary (AdvQ AdvR : Type) : Type 1 :=
  ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) AdvQ AdvR

end Cslib.Crypto.Protocols.UC
end
