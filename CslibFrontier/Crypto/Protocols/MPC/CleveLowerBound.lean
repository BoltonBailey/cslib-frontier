/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.PrefixView
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Crypto.Protocols.MPC.NoOracle
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.RestrictSupport
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Two-Party Fail-Stop Coin-Flipping Bias Lower Bound

This module proves an information-theoretic two-party `r`-message fail-stop coin-flipping bias
lower bound after [Cleve1986] (Section 2.2, pp. 365–367) in the approximate honest-agreement
setting, together with zero-round trade-offs, impossibility of zero-bias two-party coin flipping,
and a bridge to two-party point-to-point protocols in `Cslib.Crypto.Protocols.MPC.Protocol`.

## Scope and model

Compared to the full results of [Cleve1986], this module proves the unconditional two-party
`r`-message single-message fail-stop step with approximate honest agreement. Operational
quit-message semantics and the multiparty `n = 2t` / `⌈n / 2⌉` reduction are in
`CslibFrontier.Crypto.Protocols.MPC.CleveMultiparty`; the computational model, `IsPPT` aborting
strategies, and asymptotic impossibility theorems are in
`CslibFrontier.Crypto.Protocols.MPC.CleveComputational`.

A `TwoPartyCoinFlip r` models `r` sequential single-message rounds over independent finite private
coin distributions `coins₀ : PMF Coins₀` and `coins₁ : PMF Coins₁`, equipped with **abstract
backup output tables** `out₀, out₁ : Fin (r + 1) → Coins₀ × Coins₁ → Bool` satisfying two
invariants: initial independence (`out₀ 0` depends only on `Coins₀`, `out₁ 0` only on `Coins₁`)
and constancy on a party's own send rounds. Honest agreement is not assumed exact; instead
`disagreeProb` measures `Pr[out₀ (Fin.last r) ≠ out₁ (Fin.last r)]` (with `1 - disagreeProb =
Pr[out₀ (Fin.last r) = out₁ (Fin.last r)]`, matching the `ε`-consistency condition
`Pr[a = b] ≥ 1 / 2 + ε` of [Cleve1986], Section 2.1, p. 365). Because `out₀` and `out₁` take the
full pair `(c₀, c₁)`, these abstract invariants alone still permit a receiving party's table to
depend on an unsent private coin; the operational prefix-view causality interpretation enters in
the `PrefixBackup` bridge for `MPC.Protocol 2 noOracleSpec`, where the corrupt sender's abort
decision reads its own prefix view and the honest party outputs from its selected prefix view
(`PrefixBackup.abortOutOfViews`).

On the abstract tables, `AbortStrategy r` specifies either an initial abort before round `0`
(`abortInitial corrupt`) or, at round `t : Fin r`, comparing `sender t`'s pre-round backup entry
to `trigger : Bool` and selecting the other party's pre-round entry on equality and post-round
entry otherwise (`condAbort t trigger`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.TwoPartyCoinFlip`: abstract `r`-message two-party
  bit-selection backup tables with independent finite private coins, initial independence, and
  send-round constancy (allowing approximate honest agreement).
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.AbortStrategy`: explicit fail-stop abort strategies
  (`abortInitial` and `condAbort`).
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.TwoPartyCoinFlip.jointCoins`, `.honestProb`,
  `.disagreeProb`, `.abortOut`, `.abortProb`, `.honestBias`: joint coin law, party-`0` honest
  output probability, honest disagreement probability, post-abort honest output bit and
  probability, and absolute bias relative to `honestProb`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.TwoPartyCoinFlip.ofProbComp`: build a
  `TwoPartyCoinFlip r` from arbitrary `ProbComp` private coin samplers (without `[Fintype]` or
  `[Finite]` on the coin types) by restricting each sampler to its finite support.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.roundSender`, `.roundReceiver`, `.PrefixBackup`,
  `.PrefixBackup.abortOutOfViews`: prefix-view fallback interface for
  `MPC.Protocol 2 noOracleSpec` (built on `CslibFrontier.Crypto.Protocols.MPC.PrefixView`).
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.twoPartyCoinFlipOfMpcProtocol`: bridge from a
  self-message-free `MPC.Protocol 2 noOracleSpec` with `PrefixBackup` (allowing approximate
  agreement and arbitrary coin types) to `TwoPartyCoinFlip sc.length`.

## Main results

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_telescope_bound`: quantitative bias sum bound
  `1 - 2 * disagreeProb - |2 * p - 1| ≤ 2 * |abortProb (.abortInitial corrupt) - p| + 2 * ∑ t, ...`
  for any reference probability `p : ℝ`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_exists_biasing_abort`: for every `r : ℕ`,
  `P : TwoPartyCoinFlip r`, and reference probability `p : ℝ`, some `strat : AbortStrategy r`
  satisfies `(1 - 2 * P.disagreeProb - |2 * p - 1|) / (4 * r + 2) ≤ |P.abortProb strat - p|`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_exists_half_biasing_abort`: bias-from-`1/2`
  form matching [Cleve1986] (Section 2.2, pp. 365–367): some `strat : AbortStrategy r` satisfies
  `(1 / 2 - P.disagreeProb) / (2 * r + 1) ≤ |P.abortProb strat - 1 / 2|` (which yields
  `ε / (4 * R + 1)` for `ε`-consistent protocols with `r = 2 * R` single messages).
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_zero_round_bound`: every `0`-message
  backup-table instance satisfies
  `P.honestProb ≤ P.disagreeProb ∨ 1 - P.disagreeProb ≤ P.honestProb`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.not_exists_perfectly_fair_twoParty_coinFlip`: no
  `r`-message `TwoPartyCoinFlip r` with `disagreeProb ≤ δ` and `honestProb = p ∈ (δ, 1 - δ)`
  achieves zero abort bias.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.honestProb_twoPartyCoinFlipOfMpcProtocol`,
  `.disagreeProb_twoPartyCoinFlipOfMpcProtocol`, `.abortProb_twoPartyCoinFlipOfMpcProtocol`,
  `.mpc_cleve_exists_biasing_abort`, `.mpc_cleve_exists_half_biasing_abort`: probability
  transport and approximate-agreement bias lower bounds stated directly on the evaluated view
  distribution of `MPC.Protocol 2 noOracleSpec`.

## References

* [R. Cleve, *Limits on the Security of Coin Flips when Half the Processors Are Faulty*][Cleve1986],
  Sections 2.1–2.2, pp. 364–367.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.CleveLowerBound

open Cslib.BitString Cslib.Crypto.Protocols.MPC Cslib.Probability.PMF
open scoped ENNReal

universe u v

/-! ### Private finite-sum and signed-bit helpers -/

private theorem fin_sum_telescope {r : ℕ} (g : Fin (r + 1) → ℝ) :
    ∑ t : Fin r, (g t.succ - g t.castSucc) = g (Fin.last r) - g 0 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun k : Fin (n + 1) => g k.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at h
    rw [h]
    change g (Fin.last n).castSucc - g 0 + (g (Fin.last (n + 1)) - g (Fin.last n).castSucc) =
      g (Fin.last (n + 1)) - g 0
    ring

private theorem toReal_map_true_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (b : α → Bool) :
    (μ.map b true).toReal = ∑ a, (μ a).toReal * bitVal ℝ (b a) := by
  rw [map_apply_toReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases b a <;> simp

private theorem signVal_step_pointwise (a b₀ b₁ : Bool) :
    signVal a * signVal b₁ - signVal a * signVal b₀ =
      2 * (bitVal ℝ (if a = false then b₀ else b₁) -
           bitVal ℝ (if a = true then b₀ else b₁)) := by
  cases a <;> cases b₀ <;> cases b₁ <;> norm_num

private theorem signVal_mul_eq (a b : Bool) :
    signVal a * signVal b = 1 - 2 * bitVal ℝ (decide (a ≠ b)) := by
  cases a <;> cases b <;> norm_num

private theorem toReal_map_eq_eq_one_sub_ne {α : Type*} (μ : PMF α) (f g : α → Bool) :
    (μ.map (fun a => decide (f a = g a)) true).toReal =
      1 - (μ.map (fun a => decide (f a ≠ g a)) true).toReal := by
  have h : (μ.map (fun a => decide (f a = g a))) true =
      (μ.map (fun a => decide (f a ≠ g a))) false := by
    rw [PMF.map_apply, PMF.map_apply]
    exact tsum_congr fun a => by cases f a <;> cases g a <;> simp
  rw [h, toReal_false_eq_one_sub]

/-! ### Abstract backup tables with invariants -/

/-- Abstract backup output tables for an `r`-message two-party bit-selection scheme over
independent finite private coin spaces. Because `out₀` and `out₁` read the full pair
`Coins₀ × Coins₁`, the fields here record only the two structural invariants needed for the
telescoping inequality (initial independence and constancy on a party's own send rounds), without
assuming exact honest agreement (measured by `disagreeProb`) or enforcing message-level causality;
operational prefix-view causality is enforced by `PrefixBackup` in the `MPC.Protocol 2 noOracleSpec`
bridge below. -/
structure TwoPartyCoinFlip (r : ℕ) where
  /-- Private coin space of party `0`. -/
  Coins₀ : Type u
  /-- Private coin space of party `1`. -/
  Coins₁ : Type v
  /-- Finiteness of party `0`'s coin space. -/
  [fintypeCoins₀ : Fintype Coins₀]
  /-- Finiteness of party `1`'s coin space. -/
  [fintypeCoins₁ : Fintype Coins₁]
  /-- Independent private coin distribution of party `0`. -/
  coins₀ : PMF Coins₀
  /-- Independent private coin distribution of party `1`. -/
  coins₁ : PMF Coins₁
  /-- Party sending message `t : Fin r`. -/
  sender : Fin r → Fin 2
  /-- Party `0`'s fallback output bit after `t` messages have been delivered. -/
  out₀ : Fin (r + 1) → Coins₀ × Coins₁ → Bool
  /-- Party `1`'s fallback output bit after `t` messages have been delivered. -/
  out₁ : Fin (r + 1) → Coins₀ × Coins₁ → Bool
  /-- Before any messages are exchanged, party `0`'s fallback bit depends only on `Coins₀`. -/
  out₀_zero_indep : ∃ f : Coins₀ → Bool, ∀ c₀ c₁, out₀ 0 (c₀, c₁) = f c₀
  /-- Before any messages are exchanged, party `1`'s fallback bit depends only on `Coins₁`. -/
  out₁_zero_indep : ∃ g : Coins₁ → Bool, ∀ c₀ c₁, out₁ 0 (c₀, c₁) = g c₁
  /-- Party `0`'s fallback bit stays fixed in rounds where party `0` sends. -/
  out₀_step_const : ∀ t : Fin r, sender t = 0 → ∀ c, out₀ t.succ c = out₀ t.castSucc c
  /-- Party `1`'s fallback bit stays fixed in rounds where party `1` sends. -/
  out₁_step_const : ∀ t : Fin r, sender t = 1 → ∀ c, out₁ t.succ c = out₁ t.castSucc c

attribute [instance] TwoPartyCoinFlip.fintypeCoins₀ TwoPartyCoinFlip.fintypeCoins₁

/-- Explicit fail-stop abort strategies for an `r`-message two-party coin-flipping protocol. -/
inductive AbortStrategy (r : ℕ) : Type
  /-- The `corrupt` party aborts before round `0`; the honest party outputs its initial backup bit.
  -/
  | abortInitial (corrupt : Fin 2)
  /-- At round `t`, the corrupt `sender t` compares its pre-round backup bit to `trigger`, aborting
  before sending message `t` on equality and immediately after sending otherwise. -/
  | condAbort (t : Fin r) (trigger : Bool)
  deriving DecidableEq

instance (r : ℕ) : Nonempty (AbortStrategy r) := ⟨.abortInitial 0⟩

namespace TwoPartyCoinFlip

variable {r : ℕ}

/-- Independent joint private coin distribution `coins₀ ⊗ coins₁`. -/
noncomputable def jointCoins (P : TwoPartyCoinFlip.{u, v} r) : PMF (P.Coins₀ × P.Coins₁) :=
  P.coins₀.bind fun c₀ => P.coins₁.map (c₀, ·)

/-- Pointwise mass of `jointCoins` is the product of the two marginal coin masses. -/
@[simp] theorem jointCoins_apply (P : TwoPartyCoinFlip.{u, v} r) (c : P.Coins₀ × P.Coins₁) :
    P.jointCoins c = P.coins₀ c.1 * P.coins₁ c.2 :=
  bind_map_prodMk_apply P.coins₀ (fun _ => P.coins₁) c

/-- Probability that party `0` outputs `true` in an honest execution of `P`. -/
noncomputable def honestProb (P : TwoPartyCoinFlip.{u, v} r) : ℝ :=
  (P.jointCoins.map (P.out₀ (Fin.last r)) true).toReal

/-- Sum expansion of `honestProb` over joint coin profiles. -/
theorem honestProb_eq (P : TwoPartyCoinFlip.{u, v} r) :
    P.honestProb = ∑ c, (P.jointCoins c).toReal * (if P.out₀ (Fin.last r) c then 1 else 0) := by
  rw [honestProb, toReal_map_true_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases P.out₀ (Fin.last r) c <;> simp

/-- `honestProb` is nonnegative. -/
theorem honestProb_nonneg (P : TwoPartyCoinFlip.{u, v} r) : 0 ≤ P.honestProb :=
  ENNReal.toReal_nonneg

/-- `honestProb` is at most `1`. -/
theorem honestProb_le_one (P : TwoPartyCoinFlip.{u, v} r) : P.honestProb ≤ 1 :=
  toReal_apply_le_one _ _

/-- Probability that the two parties disagree on their final output bit in an honest execution of
`P`: `Pr[out₀ (Fin.last r) ≠ out₁ (Fin.last r)]`. -/
noncomputable def disagreeProb (P : TwoPartyCoinFlip.{u, v} r) : ℝ :=
  (P.jointCoins.map (fun c => decide (P.out₀ (Fin.last r) c ≠ P.out₁ (Fin.last r) c)) true).toReal

/-- Sum expansion of `disagreeProb` over joint coin profiles. -/
theorem disagreeProb_eq (P : TwoPartyCoinFlip.{u, v} r) :
    P.disagreeProb =
      ∑ c, (P.jointCoins c).toReal *
        (if P.out₀ (Fin.last r) c ≠ P.out₁ (Fin.last r) c then 1 else 0) := by
  rw [disagreeProb, toReal_map_true_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : P.out₀ (Fin.last r) c ≠ P.out₁ (Fin.last r) c <;> simp [h]

/-- `disagreeProb` is nonnegative. -/
theorem disagreeProb_nonneg (P : TwoPartyCoinFlip.{u, v} r) : 0 ≤ P.disagreeProb :=
  ENNReal.toReal_nonneg

/-- `disagreeProb` is at most `1`. -/
theorem disagreeProb_le_one (P : TwoPartyCoinFlip.{u, v} r) : P.disagreeProb ≤ 1 :=
  toReal_apply_le_one _ _

/-- Complementing `disagreeProb` yields the honest agreement probability
`Pr[out₀ (Fin.last r) = out₁ (Fin.last r)]`. -/
theorem one_sub_disagreeProb_eq (P : TwoPartyCoinFlip.{u, v} r) :
    1 - P.disagreeProb =
      (P.jointCoins.map
        (fun c => decide (P.out₀ (Fin.last r) c = P.out₁ (Fin.last r) c)) true).toReal :=
  (toReal_map_eq_eq_one_sub_ne P.jointCoins (P.out₀ (Fin.last r)) (P.out₁ (Fin.last r))).symm

/-- Exact honest agreement on the product coin support implies `disagreeProb = 0`. -/
theorem disagreeProb_eq_zero_of_agreement (P : TwoPartyCoinFlip.{u, v} r)
    (hagree : ∀ c₀ ∈ P.coins₀.support, ∀ c₁ ∈ P.coins₁.support,
      P.out₀ (Fin.last r) (c₀, c₁) = P.out₁ (Fin.last r) (c₀, c₁)) :
    P.disagreeProb = 0 := by
  rw [disagreeProb_eq]
  have hzero :
      ∑ c, (P.jointCoins c).toReal *
          (if P.out₀ (Fin.last r) c ≠ P.out₁ (Fin.last r) c then (1 : ℝ) else 0) =
        ∑ c, (P.jointCoins c).toReal * 0 :=
    sum_toReal_mul_congr_support P.jointCoins fun ⟨c₀, c₁⟩ hc => by
      simp only [PMF.mem_support_iff, jointCoins_apply, ne_eq, mul_eq_zero, not_or] at hc
      have heq := hagree c₀ ((PMF.mem_support_iff _ _).mpr hc.1)
        c₁ ((PMF.mem_support_iff _ _).mpr hc.2)
      simp [heq]
  rw [hzero]
  simp

/-- The honest `true`-output probabilities of parties `0` and `1` differ by at most
`disagreeProb`. -/
theorem abs_honestProb_sub_out₁_le_disagreeProb (P : TwoPartyCoinFlip.{u, v} r) :
    |P.honestProb - (P.jointCoins.map (P.out₁ (Fin.last r)) true).toReal| ≤ P.disagreeProb := by
  rw [honestProb, disagreeProb, toReal_map_true_eq_sum, toReal_map_true_eq_sum,
    toReal_map_true_eq_sum, ← Finset.sum_sub_distrib]
  calc |∑ c, ((P.jointCoins c).toReal * bitVal ℝ (P.out₀ (Fin.last r) c) -
          (P.jointCoins c).toReal * bitVal ℝ (P.out₁ (Fin.last r) c))|
      ≤ ∑ c, |(P.jointCoins c).toReal * bitVal ℝ (P.out₀ (Fin.last r) c) -
          (P.jointCoins c).toReal * bitVal ℝ (P.out₁ (Fin.last r) c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c, (P.jointCoins c).toReal *
          bitVal ℝ (decide (P.out₀ (Fin.last r) c ≠ P.out₁ (Fin.last r) c)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        congr 1
        cases P.out₀ (Fin.last r) c <;> cases P.out₁ (Fin.last r) c <;> norm_num

/-- Output bit produced by the honest party when the corrupt party plays `strat` on `c`. -/
@[expose] def abortOut (P : TwoPartyCoinFlip.{u, v} r) :
    AbortStrategy r → P.Coins₀ × P.Coins₁ → Bool
  | .abortInitial 0, c => P.out₁ 0 c
  | .abortInitial 1, c => P.out₀ 0 c
  | .condAbort t trigger, c =>
    if P.sender t = 0 then
      if P.out₀ t.castSucc c = trigger then P.out₁ t.castSucc c else P.out₁ t.succ c
    else
      if P.out₁ t.castSucc c = trigger then P.out₀ t.castSucc c else P.out₀ t.succ c

/-- Probability that the honest party outputs `true` under fail-stop strategy `strat`. -/
noncomputable def abortProb (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) : ℝ :=
  (P.jointCoins.map (P.abortOut strat) true).toReal

/-- Sum expansion of `abortProb` over joint coin profiles. -/
theorem abortProb_eq (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    P.abortProb strat = ∑ c, (P.jointCoins c).toReal * (if P.abortOut strat c then 1 else 0) := by
  rw [abortProb, toReal_map_true_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases P.abortOut strat c <;> simp

/-- `abortProb` is nonnegative. -/
theorem abortProb_nonneg (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    0 ≤ P.abortProb strat :=
  ENNReal.toReal_nonneg

/-- `abortProb` is at most `1`. -/
theorem abortProb_le_one (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    P.abortProb strat ≤ 1 :=
  toReal_apply_le_one _ _

/-- Absolute bias induced on the honest party's output probability by strategy `strat` relative to
party `0`'s honest probability `honestProb`. -/
noncomputable def honestBias (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) : ℝ :=
  |P.abortProb strat - P.honestProb|

/-- Definitional equation for `honestBias`. -/
theorem honestBias_eq (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    P.honestBias strat = |P.abortProb strat - P.honestProb| := by
  rfl

/-- `honestBias` is nonnegative. -/
theorem honestBias_nonneg (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    0 ≤ P.honestBias strat :=
  abs_nonneg _

/-- Build a `TwoPartyCoinFlip r` from arbitrary `ProbComp` private coin samplers (without requiring
`Fintype` or `Finite` on `α` or `β`) by restricting each sampler to its finite support. -/
noncomputable def ofProbComp {α β : Type} (samp₀ : ProbComp α) (samp₁ : ProbComp β)
    (sender : Fin r → Fin 2)
    (out₀ out₁ : Fin (r + 1) → α × β → Bool)
    (h₀ : ∃ f : α → Bool, ∀ c₀ c₁, out₀ 0 (c₀, c₁) = f c₀)
    (h₁ : ∃ g : β → Bool, ∀ c₀ c₁, out₁ 0 (c₀, c₁) = g c₁)
    (hstep₀ : ∀ t : Fin r, sender t = 0 → ∀ c, out₀ t.succ c = out₀ t.castSucc c)
    (hstep₁ : ∀ t : Fin r, sender t = 1 → ∀ c, out₁ t.succ c = out₁ t.castSucc c) :
    TwoPartyCoinFlip r where
  Coins₀ := {c : α // c ∈ (ProbComp.eval samp₀).support}
  Coins₁ := {c : β // c ∈ (ProbComp.eval samp₁).support}
  fintypeCoins₀ := (ProbComp.eval_support_finite samp₀).fintype
  fintypeCoins₁ := (ProbComp.eval_support_finite samp₁).fintype
  coins₀ := restrictSupport (ProbComp.eval samp₀)
  coins₁ := restrictSupport (ProbComp.eval samp₁)
  sender := sender
  out₀ t c := out₀ t (c.1.val, c.2.val)
  out₁ t c := out₁ t (c.1.val, c.2.val)
  out₀_zero_indep := let ⟨f, hf⟩ := h₀; ⟨fun c₀ => f c₀.val, fun c₀ c₁ => hf c₀.val c₁.val⟩
  out₁_zero_indep := let ⟨g, hg⟩ := h₁; ⟨fun c₁ => g c₁.val, fun c₀ c₁ => hg c₀.val c₁.val⟩
  out₀_step_const t hs c := hstep₀ t hs (c.1.val, c.2.val)
  out₁_step_const t hs c := hstep₁ t hs (c.1.val, c.2.val)

private theorem map_val_jointCoins_ofProbComp {α β : Type}
    (samp₀ : ProbComp α) (samp₁ : ProbComp β)
    (sender : Fin r → Fin 2) (out₀ out₁ : Fin (r + 1) → α × β → Bool)
    (h₀ : ∃ f : α → Bool, ∀ c₀ c₁, out₀ 0 (c₀, c₁) = f c₀)
    (h₁ : ∃ g : β → Bool, ∀ c₀ c₁, out₁ 0 (c₀, c₁) = g c₁)
    (hstep₀ : ∀ t : Fin r, sender t = 0 → ∀ c, out₀ t.succ c = out₀ t.castSucc c)
    (hstep₁ : ∀ t : Fin r, sender t = 1 → ∀ c, out₁ t.succ c = out₁ t.castSucc c) :
    (ofProbComp samp₀ samp₁ sender out₀ out₁ h₀ h₁ hstep₀ hstep₁).jointCoins.map
        (fun c => (c.1.val, c.2.val)) =
      (ProbComp.eval samp₀).bind fun c₀ => (ProbComp.eval samp₁).map (c₀, ·) := by
  simp only [jointCoins, ofProbComp, PMF.map_bind, PMF.map_comp, Function.comp_def]
  conv_rhs => rw [← restrictSupport_map_val (ProbComp.eval samp₀), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun c₀ => ?_)
  dsimp only [Function.comp_def]
  conv_rhs => rw [← restrictSupport_map_val (ProbComp.eval samp₁), PMF.map_comp]
  rfl

/-- `honestProb` of `ofProbComp` equals the probability of `out₀ (Fin.last r)` under the product
`ProbComp.eval` distribution. -/
theorem honestProb_ofProbComp {α β : Type} (samp₀ : ProbComp α) (samp₁ : ProbComp β)
    (sender : Fin r → Fin 2) (out₀ out₁ : Fin (r + 1) → α × β → Bool)
    (h₀ : ∃ f : α → Bool, ∀ c₀ c₁, out₀ 0 (c₀, c₁) = f c₀)
    (h₁ : ∃ g : β → Bool, ∀ c₀ c₁, out₁ 0 (c₀, c₁) = g c₁)
    (hstep₀ : ∀ t : Fin r, sender t = 0 → ∀ c, out₀ t.succ c = out₀ t.castSucc c)
    (hstep₁ : ∀ t : Fin r, sender t = 1 → ∀ c, out₁ t.succ c = out₁ t.castSucc c) :
    (ofProbComp samp₀ samp₁ sender out₀ out₁ h₀ h₁ hstep₀ hstep₁).honestProb =
      ((((ProbComp.eval samp₀).bind fun c₀ => (ProbComp.eval samp₁).map (c₀, ·)).map
        (out₀ (Fin.last r))) true).toReal := by
  rw [honestProb, ← map_val_jointCoins_ofProbComp samp₀ samp₁ sender out₀ out₁ h₀ h₁ hstep₀ hstep₁,
    PMF.map_comp]
  rfl

/-- `disagreeProb` of `ofProbComp` equals the disagreement probability under the product
`ProbComp.eval` distribution. -/
theorem disagreeProb_ofProbComp {α β : Type} (samp₀ : ProbComp α) (samp₁ : ProbComp β)
    (sender : Fin r → Fin 2) (out₀ out₁ : Fin (r + 1) → α × β → Bool)
    (h₀ : ∃ f : α → Bool, ∀ c₀ c₁, out₀ 0 (c₀, c₁) = f c₀)
    (h₁ : ∃ g : β → Bool, ∀ c₀ c₁, out₁ 0 (c₀, c₁) = g c₁)
    (hstep₀ : ∀ t : Fin r, sender t = 0 → ∀ c, out₀ t.succ c = out₀ t.castSucc c)
    (hstep₁ : ∀ t : Fin r, sender t = 1 → ∀ c, out₁ t.succ c = out₁ t.castSucc c) :
    (ofProbComp samp₀ samp₁ sender out₀ out₁ h₀ h₁ hstep₀ hstep₁).disagreeProb =
      ((((ProbComp.eval samp₀).bind fun c₀ => (ProbComp.eval samp₁).map (c₀, ·)).map
        (fun c => decide (out₀ (Fin.last r) c ≠ out₁ (Fin.last r) c))) true).toReal := by
  rw [disagreeProb,
    ← map_val_jointCoins_ofProbComp samp₀ samp₁ sender out₀ out₁ h₀ h₁ hstep₀ hstep₁,
    PMF.map_comp]
  rfl

/-- `abortProb` of `ofProbComp` equals the probability of the corresponding fail-stop selection
function under the product `ProbComp.eval` distribution. -/
theorem abortProb_ofProbComp {α β : Type} (samp₀ : ProbComp α) (samp₁ : ProbComp β)
    (sender : Fin r → Fin 2) (out₀ out₁ : Fin (r + 1) → α × β → Bool)
    (h₀ : ∃ f : α → Bool, ∀ c₀ c₁, out₀ 0 (c₀, c₁) = f c₀)
    (h₁ : ∃ g : β → Bool, ∀ c₀ c₁, out₁ 0 (c₀, c₁) = g c₁)
    (hstep₀ : ∀ t : Fin r, sender t = 0 → ∀ c, out₀ t.succ c = out₀ t.castSucc c)
    (hstep₁ : ∀ t : Fin r, sender t = 1 → ∀ c, out₁ t.succ c = out₁ t.castSucc c)
    (strat : AbortStrategy r) :
    (ofProbComp samp₀ samp₁ sender out₀ out₁ h₀ h₁ hstep₀ hstep₁).abortProb strat =
      ((((ProbComp.eval samp₀).bind fun c₀ => (ProbComp.eval samp₁).map (c₀, ·)).map
        (fun c => match strat with
          | .abortInitial 0 => out₁ 0 c
          | .abortInitial 1 => out₀ 0 c
          | .condAbort t trigger =>
            if sender t = 0 then
              if out₀ t.castSucc c = trigger then out₁ t.castSucc c else out₁ t.succ c
            else
              if out₁ t.castSucc c = trigger then out₀ t.castSucc c else out₀ t.succ c))
        true).toReal := by
  rw [abortProb, ← map_val_jointCoins_ofProbComp samp₀ samp₁ sender out₀ out₁ h₀ h₁ hstep₀ hstep₁,
    PMF.map_comp]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) ?_
  refine congrArg (fun f => PMF.map f _) (funext fun c => ?_)
  cases strat with
  | abortInitial corrupt =>
    match corrupt with
    | 0 => rfl
    | 1 => rfl
  | condAbort t trigger => rfl

private noncomputable def expect (P : TwoPartyCoinFlip.{u, v} r) (f : P.Coins₀ × P.Coins₁ → ℝ) :
    ℝ :=
  ∑ c, (P.jointCoins c).toReal * f c

private theorem expect_signVal_eq (P : TwoPartyCoinFlip.{u, v} r) (b : P.Coins₀ × P.Coins₁ → Bool) :
    P.expect (fun c => signVal (b c)) = 1 - 2 * (P.jointCoins.map b true).toReal := by
  rw [toReal_map_true_eq_sum, expect]
  simp_rw [signVal_eq_one_sub_two_mul_bitVal, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

private theorem abs_expect_signVal_le_one (P : TwoPartyCoinFlip.{u, v} r)
    (b : P.Coins₀ × P.Coins₁ → Bool) :
    |P.expect (fun c => signVal (b c))| ≤ 1 := by
  calc |P.expect (fun c => signVal (b c))|
      ≤ ∑ c, |(P.jointCoins c).toReal * signVal (b c)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c, (P.jointCoins c).toReal := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_signVal, mul_one]
    _ = 1 := sum_toReal P.jointCoins

private theorem sum_toReal_mul_marg {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (ν : PMF β) (h : α → ℝ) :
    ∑ a, ∑ b, (μ a).toReal * (ν b).toReal * h a = ∑ a, (μ a).toReal * h a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ b, (μ a).toReal * (ν b).toReal * h a
      = (μ a).toReal * h a * ∑ b, (ν b).toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (μ a).toReal * h a := by rw [sum_toReal, mul_one]

private theorem expect_prod_indep (P : TwoPartyCoinFlip.{u, v} r)
    (f : P.Coins₀ → ℝ) (g : P.Coins₁ → ℝ) :
    P.expect (fun (c₀, c₁) => f c₀ * g c₁) =
      P.expect (fun (c₀, _) => f c₀) * P.expect (fun (_, c₁) => g c₁) := by
  have h1 : P.expect (fun (c₀, _) => f c₀) = ∑ c₀, (P.coins₀ c₀).toReal * f c₀ := by
    simpa only [expect, jointCoins_apply, ENNReal.toReal_mul, Fintype.sum_prod_type] using
      sum_toReal_mul_marg P.coins₀ P.coins₁ f
  have h2 : P.expect (fun (_, c₁) => g c₁) = ∑ c₁, (P.coins₁ c₁).toReal * g c₁ := by
    simp only [expect, jointCoins_apply, ENNReal.toReal_mul, Fintype.sum_prod_type_right,
      mul_comm (P.coins₀ _).toReal]
    exact sum_toReal_mul_marg P.coins₁ P.coins₀ g
  rw [h1, h2, Finset.sum_mul_sum]
  simp only [expect, jointCoins_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem expect_signVal_step_eq (P : TwoPartyCoinFlip.{u, v} r) (t : Fin r) :
    P.expect (fun c => signVal (P.out₀ t.succ c) * signVal (P.out₁ t.succ c)) -
        P.expect (fun c => signVal (P.out₀ t.castSucc c) * signVal (P.out₁ t.castSucc c)) =
      2 * (P.abortProb (.condAbort t false) - P.abortProb (.condAbort t true)) := by
  have hpt : ∀ c, signVal (P.out₀ t.succ c) * signVal (P.out₁ t.succ c) -
        signVal (P.out₀ t.castSucc c) * signVal (P.out₁ t.castSucc c) =
      2 * (bitVal ℝ (P.abortOut (.condAbort t false) c) -
           bitVal ℝ (P.abortOut (.condAbort t true) c)) := by
    intro c
    by_cases hs : P.sender t = 0
    · rw [P.out₀_step_const t hs c]
      simp only [abortOut, hs, ↓reduceIte]
      exact signVal_step_pointwise _ _ _
    · have hs1 : P.sender t = 1 := by omega
      rw [P.out₁_step_const t hs1 c]
      simp only [abortOut, hs, ↓reduceIte]
      rw [mul_comm (signVal (P.out₀ t.succ c)), mul_comm (signVal (P.out₀ t.castSucc c))]
      exact signVal_step_pointwise _ _ _
  sum_ring [expect, abortProb, toReal_map_true_eq_sum, fun c => sub_eq_iff_eq_add.mp (hpt c)]

private theorem telescope_abort_eq (P : TwoPartyCoinFlip.{u, v} r) :
    (1 - 2 * P.disagreeProb) -
        P.expect (fun c => signVal (P.out₀ 0 c)) * P.expect (fun c => signVal (P.out₁ 0 c)) =
      2 * ∑ t : Fin r, (P.abortProb (.condAbort t false) - P.abortProb (.condAbort t true)) := by
  rcases P.out₀_zero_indep with ⟨f, hf⟩
  rcases P.out₁_zero_indep with ⟨g, hg⟩
  have h0 : P.expect (fun c => signVal (P.out₀ 0 c) * signVal (P.out₁ 0 c)) =
      P.expect (fun c => signVal (P.out₀ 0 c)) * P.expect (fun c => signVal (P.out₁ 0 c)) := by
    have hfun : (fun c => signVal (P.out₀ 0 c) * signVal (P.out₁ 0 c)) =
        fun (c₀, c₁) => signVal (f c₀) * signVal (g c₁) :=
      funext fun ⟨c₀, c₁⟩ => by rw [hf c₀ c₁, hg c₀ c₁]
    have hf' : (fun c => signVal (P.out₀ 0 c)) = fun (c₀, _) => signVal (f c₀) :=
      funext fun ⟨c₀, c₁⟩ => by rw [hf c₀ c₁]
    have hg' : (fun c => signVal (P.out₁ 0 c)) = fun (_, c₁) => signVal (g c₁) :=
      funext fun ⟨c₀, c₁⟩ => by rw [hg c₀ c₁]
    rw [hfun, hf', hg']
    exact P.expect_prod_indep (fun c₀ => signVal (f c₀)) (fun c₁ => signVal (g c₁))
  have hlast : P.expect (fun c =>
      signVal (P.out₀ (Fin.last r) c) * signVal (P.out₁ (Fin.last r) c)) =
      1 - 2 * P.disagreeProb := by
    rw [expect, disagreeProb, toReal_map_true_eq_sum]
    simp_rw [signVal_mul_eq, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [← h0, ← hlast, ← fin_sum_telescope fun k =>
      P.expect (fun c => signVal (P.out₀ k c) * signVal (P.out₁ k c)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => P.expect_signVal_step_eq t

end TwoPartyCoinFlip

/-! ### Quantitative bias lower bound and fairness impossibility -/

/-- Quantitative telescoping bias bound on abstract `r`-message backup tables `TwoPartyCoinFlip r`
with approximate honest agreement (the core information-theoretic inequality behind [Cleve1986],
Section 2.2, pp. 365–367), valid for any reference probability `p : ℝ` and either choice of
`corrupt : Fin 2` in the initial abort. Operational prefix-view causality is added by the
`PrefixBackup` bridge (`mpc_cleve_exists_biasing_abort`). -/
theorem cleve_telescope_bound {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r) (corrupt : Fin 2) (p : ℝ) :
    1 - 2 * P.disagreeProb - |2 * p - 1| ≤
      2 * |P.abortProb (.abortInitial corrupt) - p| +
        2 * ∑ t : Fin r,
          (|P.abortProb (.condAbort t false) - p| + |P.abortProb (.condAbort t true) - p|) := by
  have htri (q : ℝ) : |1 - 2 * q| ≤ |2 * p - 1| + 2 * |q - p| := by
    have hsplit : 1 - 2 * q = -(2 * p - 1) - 2 * (q - p) := by ring
    rw [hsplit]
    calc |-(2 * p - 1) - 2 * (q - p)|
        ≤ |-(2 * p - 1)| + |2 * (q - p)| := abs_sub _ _
      _ = |2 * p - 1| + 2 * |q - p| := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hprod (b₁ b₂ : P.Coins₀ × P.Coins₁ → Bool) :
      P.expect (fun c => signVal (b₁ c)) * P.expect (fun c => signVal (b₂ c)) ≤
        |2 * p - 1| + 2 * |(P.jointCoins.map b₁ true).toReal - p| := by
    calc P.expect (fun c => signVal (b₁ c)) * P.expect (fun c => signVal (b₂ c))
        ≤ |P.expect (fun c => signVal (b₁ c)) * P.expect (fun c => signVal (b₂ c))| :=
          le_abs_self _
      _ = |P.expect (fun c => signVal (b₁ c))| * |P.expect (fun c => signVal (b₂ c))| :=
          abs_mul _ _
      _ ≤ |P.expect (fun c => signVal (b₁ c))| * 1 :=
          mul_le_mul_of_nonneg_left (P.abs_expect_signVal_le_one b₂) (abs_nonneg _)
      _ = |1 - 2 * (P.jointCoins.map b₁ true).toReal| := by rw [mul_one, P.expect_signVal_eq]
      _ ≤ |2 * p - 1| + 2 * |(P.jointCoins.map b₁ true).toReal - p| :=
          htri _
  have hinit : P.expect (fun c => signVal (P.out₀ 0 c)) *
        P.expect (fun c => signVal (P.out₁ 0 c)) ≤
      |2 * p - 1| + 2 * |P.abortProb (.abortInitial corrupt) - p| := by
    match corrupt with
    | 0 =>
      rw [mul_comm]
      exact hprod (P.out₁ 0) (P.out₀ 0)
    | 1 =>
      exact hprod (P.out₀ 0) (P.out₁ 0)
  have hsteps :
      ∑ t : Fin r, (P.abortProb (.condAbort t false) - P.abortProb (.condAbort t true)) ≤
        ∑ t : Fin r,
          (|P.abortProb (.condAbort t false) - p| + |P.abortProb (.condAbort t true) - p|) := by
    refine Finset.sum_le_sum fun t _ => ?_
    linarith [le_abs_self (P.abortProb (.condAbort t false) - p),
      neg_le_abs (P.abortProb (.condAbort t true) - p)]
  linarith [P.telescope_abort_eq]

/-- Information-theoretic fail-stop bias lower bound on abstract `r`-message backup tables
`TwoPartyCoinFlip r` with approximate honest agreement after [Cleve1986] (Section 2.2,
pp. 365–367; unconditional step without `IsPPT` certification; see `mpc_cleve_exists_biasing_abort`
for the prefix-view causal `MPC.Protocol` statement): for every `r : ℕ`, `P : TwoPartyCoinFlip r`,
and reference probability `p : ℝ` (e.g., `P.honestProb`), some `strat : AbortStrategy r` satisfies
`(1 - 2 * P.disagreeProb - |2 * p - 1|) / (4 * r + 2) ≤ |P.abortProb strat - p|`. -/
theorem cleve_exists_biasing_abort {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r) (p : ℝ) :
    ∃ strat : AbortStrategy r,
      (1 - 2 * P.disagreeProb - |2 * p - 1|) / (4 * r + 2 : ℝ) ≤ |P.abortProb strat - p| := by
  by_contra h
  push Not at h
  set β : ℝ := (1 - 2 * P.disagreeProb - |2 * p - 1|) / (4 * r + 2 : ℝ)
  have hsum :
      ∑ t : Fin r,
          (|P.abortProb (.condAbort t false) - p| + |P.abortProb (.condAbort t true) - p|) ≤
        2 * (r : ℝ) * β := by
    calc ∑ t : Fin r,
          (|P.abortProb (.condAbort t false) - p| + |P.abortProb (.condAbort t true) - p|)
        ≤ ∑ _t : Fin r, (β + β) :=
          Finset.sum_le_sum fun t _ => add_le_add (le_of_lt (h _)) (le_of_lt (h _))
      _ = 2 * (r : ℝ) * β := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hdenom : (0 : ℝ) < 4 * r + 2 := by positivity
  have hmul : (4 * r + 2 : ℝ) * β = 1 - 2 * P.disagreeProb - |2 * p - 1| := by
    simp only [β]
    field_simp
  linarith [cleve_telescope_bound P 1 p, h (.abortInitial 1)]

/-- Bias-from-`1/2` specialization matching [Cleve1986] (Section 2.2, pp. 365–367; unconditional
step without `IsPPT` certification): for every `r : ℕ` and `P : TwoPartyCoinFlip r`, some explicit
fail-stop strategy satisfies `(1 / 2 - P.disagreeProb) / (2 * r + 1) ≤ |P.abortProb strat - 1 / 2|`.
When `P` is `ε`-consistent (`1 / 2 + ε ≤ 1 - P.disagreeProb`) with `r = 2 * R` single messages (`R`
two-way rounds), this yields bias at least `ε / (4 * R + 1)`. -/
theorem cleve_exists_half_biasing_abort {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r) :
    ∃ strat : AbortStrategy r,
      (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ) ≤ |P.abortProb strat - 1 / 2| := by
  rcases cleve_exists_biasing_abort P (1 / 2) with ⟨strat, hstrat⟩
  refine ⟨strat, le_trans ?_ hstrat⟩
  have hpos : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have h : (1 / 2 - P.disagreeProb) / (2 * r + 1 : ℝ) =
      (1 - 2 * P.disagreeProb - |2 * (1 / 2 : ℝ) - 1|) / (4 * r + 2 : ℝ) := by
    norm_num
    field_simp
    ring
  exact h.le

/-- Zero-message abstract backup tables (`TwoPartyCoinFlip 0`) satisfy the tight trade-off
`P.honestProb ≤ P.disagreeProb ∨ 1 - P.disagreeProb ≤ P.honestProb` (in particular, exact support
agreement forces `P.honestProb = 0 ∨ P.honestProb = 1`). -/
theorem cleve_zero_round_bound (P : TwoPartyCoinFlip.{u, v} 0) :
    P.honestProb ≤ P.disagreeProb ∨ 1 - P.disagreeProb ≤ P.honestProb := by
  have hbias1 : |P.abortProb (.abortInitial 1) - P.honestProb| = 0 := by
    have heq : P.abortProb (.abortInitial 1) = P.honestProb := rfl
    rw [heq, sub_self, abs_zero]
  have hbound := cleve_telescope_bound P 1 P.honestProb
  simp only [Finset.univ_eq_empty, Finset.sum_empty, hbias1, mul_zero, add_zero] at hbound
  rcases le_or_gt (2 * P.honestProb - 1) 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at hbound
    exact Or.inl (by linarith)
  · rw [abs_of_pos hpos] at hbound
    exact Or.inr (by linarith)

/-- Impossibility of zero-bias fail-stop abort on abstract `r`-message backup tables
`TwoPartyCoinFlip r` with disagreement error at most `δ` and target probability
`p ∈ (δ, 1 - δ)` (unconditional step after [Cleve1986]). -/
theorem not_exists_perfectly_fair_twoParty_coinFlip (r : ℕ) {p δ : ℝ}
    (hp0 : δ < p) (hp1 : p < 1 - δ) :
    ¬ ∃ P : TwoPartyCoinFlip.{u, v} r,
        P.disagreeProb ≤ δ ∧ P.honestProb = p ∧
          ∀ strat : AbortStrategy r, P.honestBias strat = 0 := by
  rintro ⟨P, hδ, rfl, hzero⟩
  rcases cleve_exists_biasing_abort P P.honestProb with ⟨strat, hstrat⟩
  rw [← TwoPartyCoinFlip.honestBias_eq, hzero strat] at hstrat
  have habs : |2 * P.honestProb - 1| < 1 - 2 * δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hnum : 0 < 1 - 2 * P.disagreeProb - |2 * P.honestProb - 1| := by linarith
  have hpos : 0 < (1 - 2 * P.disagreeProb - |2 * P.honestProb - 1|) / (4 * r + 2 : ℝ) := by
    positivity
  linarith

/-! ### Bridge to `Cslib.Crypto.Protocols.MPC.Protocol 2 noOracleSpec` -/

/-- Sender of a round in a plain point-to-point schedule (`noOracleSpec`). -/
@[expose] def roundSender {m : ℕ} : Round m noOracleSpec → Fin m
  | .message sender _ _ => sender
  | .oracle op _ => op.elim

/-- Receiver of a round in a plain point-to-point schedule (`noOracleSpec`). -/
@[expose] def roundReceiver {m : ℕ} : Round m noOracleSpec → Fin m
  | .message _ receiver _ => receiver
  | .oracle op _ => op.elim

/-- Prefix-view backup (fallback) output rules for a two-party inputless Boolean protocol over
`noOracleSpec`. -/
structure PrefixBackup {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)) where
  /-- Fallback bit computed by party `i` from its view after `t` messages. -/
  eval : (i : Fin 2) → (t : Fin (sc.length + 1)) →
    PartyView (fun _ => Unit) Coins (sc.take t.val) i → Bool
  /-- In a round where party `i` is not the receiver, its fallback bit depends only on its
  length-`t` prefix view. -/
  step_const_of_ne_receiver :
    ∀ (i : Fin 2) (t : Fin sc.length)
      (v : PartyView (fun _ => Unit) Coins (sc.take (t.val + 1)) i),
      i ≠ roundReceiver (sc.get t) →
      eval i t.succ v = eval i t.castSucc (restrictPrefixView sc t.val v)
  /-- At completion (`t = sc.length`), the fallback bit matches `proto.outputOfView`. -/
  final_eq :
    ∀ (i : Fin 2) (v : PartyView (fun _ => Unit) Coins sc i),
      eval i (Fin.last sc.length) (prefixView sc.length v) = proto.outputOfView i v

/-- Honest party's output bit under `backup` and fail-stop strategy `strat`, extracted from the
full honest pair of views `views`. -/
@[expose] def PrefixBackup.abortOutOfViews {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    {proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)}
    (backup : PrefixBackup proto) (strat : AbortStrategy sc.length)
    (views : (i : Fin 2) → PartyView (fun _ => Unit) Coins sc i) : Bool :=
  match strat with
  | .abortInitial 0 => backup.eval 1 0 (prefixView 0 (views 1))
  | .abortInitial 1 => backup.eval 0 0 (prefixView 0 (views 0))
  | .condAbort t trigger =>
    if roundSender (sc.get t) = 0 then
      if backup.eval 0 t.castSucc (prefixView t.val (views 0)) = trigger then
        backup.eval 1 t.castSucc (prefixView t.val (views 1))
      else
        backup.eval 1 t.succ (prefixView (t.val + 1) (views 1))
    else
      if backup.eval 1 t.castSucc (prefixView t.val (views 1)) = trigger then
        backup.eval 0 t.castSucc (prefixView t.val (views 0))
      else
        backup.eval 0 t.succ (prefixView (t.val + 1) (views 0))

private def pairToFin2 {Coins : Fin 2 → Type} (c : Coins 0 × Coins 1) : (i : Fin 2) → Coins i :=
  Fin.cons c.1 (Fin.cons c.2 fun i => i.elim0)

private theorem eval_pi_two {Coins : Fin 2 → Type} (samp : (i : Fin 2) → ProbComp (Coins i)) :
    ProbComp.eval (OracleComp.pi samp) =
      ((ProbComp.eval (samp 0)).bind fun c₀ =>
        (ProbComp.eval (samp 1)).map (c₀, ·)).map pairToFin2 := by
  simp only [OracleComp.pi_succ, OracleComp.pi_zero, pmf_norm]
  rfl

private def mpcViews {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (c : Coins 0 × Coins 1) (i : Fin 2) : PartyView (fun _ => Unit) Coins sc i :=
  protocolViewDet proto (fun _ => ()) (pairToFin2 c) i

private theorem protocol_evalWith_noOracle_two {sc : Schedule 2 noOracleSpec}
    {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)) :
    proto.evalWith noOracleWorld (fun _ => ()) =
      ((ProbComp.eval (proto.sampleCoins 0)).bind fun c₀ =>
        (ProbComp.eval (proto.sampleCoins 1)).map (c₀, ·)).map
        (fun c => (mpcViews proto c, fun i => proto.outputOfView i (mpcViews proto c i))) := by
  rw [Protocol.evalWith_eq, eval_pi_two, PMF.bind_map]
  simp_rw [stepsEvalWith_noOracle_eq_pure, PMF.pure_map]
  rfl

/-- Convert a two-party inputless Boolean `MPC.Protocol 2 noOracleSpec` (without self-messages,
with causal `PrefixBackup` rules, allowing approximate honest agreement and arbitrary coin types)
into a `TwoPartyCoinFlip sc.length`. -/
noncomputable def twoPartyCoinFlipOfMpcProtocol
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t)) :
    TwoPartyCoinFlip sc.length :=
  TwoPartyCoinFlip.ofProbComp (proto.sampleCoins 0) (proto.sampleCoins 1)
    (fun t => roundSender (sc.get t))
    (fun t c => backup.eval 0 t (prefixView t.val (mpcViews proto c 0)))
    (fun t c => backup.eval 1 t (prefixView t.val (mpcViews proto c 1)))
    ⟨fun c₀ => backup.eval 0 0 ⟨(), c₀, ()⟩, fun _ _ => rfl⟩
    ⟨fun c₁ => backup.eval 1 0 ⟨(), c₁, ()⟩, fun _ _ => by
      simp [prefixView, takeReceived, mpcViews, protocolViewDet, pairToFin2]⟩
    (fun t hs c => by
      have hne : (0 : Fin 2) ≠ roundReceiver (sc.get t) := by
        rw [← hs]
        exact hneq t
      simpa [restrictPrefixView_prefixView] using
        backup.step_const_of_ne_receiver 0 t (prefixView (t.val + 1) (mpcViews proto c 0)) hne)
    (fun t hs c => by
      have hne : (1 : Fin 2) ≠ roundReceiver (sc.get t) := by
        rw [← hs]
        exact hneq t
      simpa [restrictPrefixView_prefixView] using
        backup.step_const_of_ne_receiver 1 t (prefixView (t.val + 1) (mpcViews proto c 1)) hne)

/-- The `honestProb` of `twoPartyCoinFlipOfMpcProtocol` equals the real probability that party
`0` outputs `true` under `proto.evalWith noOracleWorld (fun _ => ())`. -/
theorem honestProb_twoPartyCoinFlipOfMpcProtocol
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t)) :
    (twoPartyCoinFlipOfMpcProtocol proto backup hneq).honestProb =
      (((proto.evalWith noOracleWorld (fun _ => ())).map fun res => res.2 0) true).toReal := by
  rw [twoPartyCoinFlipOfMpcProtocol, TwoPartyCoinFlip.honestProb_ofProbComp,
    protocol_evalWith_noOracle_two, PMF.map_comp]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) ?_
  refine congrArg (fun f => PMF.map f _) (funext fun c => ?_)
  simpa only [Fin.val_last, Function.comp_def] using backup.final_eq 0 (mpcViews proto c 0)

/-- The `disagreeProb` of `twoPartyCoinFlipOfMpcProtocol` equals the real disagreement probability
`Pr[out₀ ≠ out₁]` under `proto.evalWith noOracleWorld (fun _ => ())`. -/
theorem disagreeProb_twoPartyCoinFlipOfMpcProtocol
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t)) :
    (twoPartyCoinFlipOfMpcProtocol proto backup hneq).disagreeProb =
      (((proto.evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 0 ≠ res.2 1)) true).toReal := by
  rw [twoPartyCoinFlipOfMpcProtocol, TwoPartyCoinFlip.disagreeProb_ofProbComp,
    protocol_evalWith_noOracle_two, PMF.map_comp]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) ?_
  refine congrArg (fun f => PMF.map f _) (funext fun c => ?_)
  simp only [Fin.val_last, Function.comp_def, backup.final_eq]

/-- The `abortProb` of `twoPartyCoinFlipOfMpcProtocol` equals the real probability that
`backup.abortOutOfViews strat` yields `true` on the honest views of `proto`. -/
theorem abortProb_twoPartyCoinFlipOfMpcProtocol
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t))
    (strat : AbortStrategy sc.length) :
    (twoPartyCoinFlipOfMpcProtocol proto backup hneq).abortProb strat =
      (((proto.evalWith noOracleWorld (fun _ => ())).map
        fun res => backup.abortOutOfViews strat res.1) true).toReal := by
  rw [twoPartyCoinFlipOfMpcProtocol, TwoPartyCoinFlip.abortProb_ofProbComp,
    protocol_evalWith_noOracle_two, PMF.map_comp]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) ?_
  refine congrArg (fun f => PMF.map f _) (funext fun c => ?_)
  cases strat with
  | abortInitial corrupt =>
    match corrupt with
    | 0 => rfl
    | 1 => rfl
  | condAbort t trigger => rfl

/-- Information-theoretic fail-stop bias lower bound for `MPC.Protocol 2 noOracleSpec` with
approximate honest agreement after [Cleve1986] (Section 2.2, pp. 365–367; unconditional two-party
`sc.length`-message step without `IsPPT` certification), stated directly on the protocol's
evaluated view distribution: the corrupt sender decides whether to abort from its own prefix view
and the honest party outputs from its selected prefix view (`backup.abortOutOfViews`). For any
reference probability `p : ℝ` (such as party `0`'s honest probability), every self-message-free
two-party inputless Boolean protocol with causal `PrefixBackup` rules admits
`strat : AbortStrategy sc.length` whose post-abort output probability differs from `p` by at least
`(1 - 2 * δ - |2 * p - 1|) / (4 * sc.length + 2)`, where `δ = Pr[out₀ ≠ out₁]`. -/
theorem mpc_cleve_exists_biasing_abort
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t))
    (p : ℝ) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let δ := ((eval.map fun res => decide (res.2 0 ≠ res.2 1)) true).toReal
    ∃ strat : AbortStrategy sc.length,
      (1 - 2 * δ - |2 * p - 1|) / (4 * sc.length + 2 : ℝ) ≤
        |((eval.map fun res => backup.abortOutOfViews strat res.1) true).toReal - p| := by
  dsimp only
  rcases cleve_exists_biasing_abort (twoPartyCoinFlipOfMpcProtocol proto backup hneq) p with
    ⟨strat, hstrat⟩
  refine ⟨strat, ?_⟩
  rwa [disagreeProb_twoPartyCoinFlipOfMpcProtocol,
    abortProb_twoPartyCoinFlipOfMpcProtocol] at hstrat

/-- Bias-from-`1/2` fail-stop lower bound for `MPC.Protocol 2 noOracleSpec` matching the
`ε`-consistent setting of [Cleve1986] (Section 2.2, pp. 365–367; unconditional step without `IsPPT`
certification): some `strat : AbortStrategy sc.length` shifts the honest party's output probability
away from `1 / 2` by at least `(agree - 1 / 2) / (2 * sc.length + 1)`, where
`agree = Pr[out₀ = out₁]`. -/
theorem mpc_cleve_exists_half_biasing_abort
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t)) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let agree := ((eval.map fun res => decide (res.2 0 = res.2 1)) true).toReal
    ∃ strat : AbortStrategy sc.length,
      (agree - 1 / 2) / (2 * sc.length + 1 : ℝ) ≤
        |((eval.map fun res => backup.abortOutOfViews strat res.1) true).toReal - 1 / 2| := by
  dsimp only
  rcases cleve_exists_half_biasing_abort (twoPartyCoinFlipOfMpcProtocol proto backup hneq) with
    ⟨strat, hstrat⟩
  refine ⟨strat, ?_⟩
  rw [abortProb_twoPartyCoinFlipOfMpcProtocol, disagreeProb_twoPartyCoinFlipOfMpcProtocol] at hstrat
  have hagree := toReal_map_eq_eq_one_sub_ne (proto.evalWith noOracleWorld (fun _ => ()))
    (fun res => res.2 0) (fun res => res.2 1)
  have hnum : (((proto.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 0 = res.2 1)) true).toReal - 1 / 2 =
      1 / 2 - (((proto.evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 0 ≠ res.2 1)) true).toReal := by
    linarith
  rwa [hnum]

end Cslib.Crypto.Protocols.MPC.CleveLowerBound
